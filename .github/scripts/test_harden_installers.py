import importlib
import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

from release_assets import WINDOWS_TARGETS, read_checksums, sha256

harden = importlib.import_module("harden-installers")
ZIP_NAMES = [f"plumb-{target}.zip" for target in WINDOWS_TARGETS.values()]
DIGEST = "a" * 64


def shell_template(checksums):
    archives = "\n".join(
        f'''        "{name}")
            _arch="test"
            _zip_ext=".zip"
            _checksum_style="sha256"
            _checksum_value="{digest}"
            _updater_name=""
            ;;'''
        for name, digest in checksums.items()
    )
    return f'''#!/bin/sh
verify_checksum() {{
    say "skipping sha256 checksum verification"
    return 0
}}
check_cmd() {{ command -v "$1" >/dev/null 2>&1; }}
err() {{ printf '%s\\n' "$1" >&2; exit 1; }}
select_archive() {{
    case "$1" in
{archives}
    esac
}}
select_archive "$3"
_file=$1
{harden.SHELL_CHECK}
printf 'extract\\n'
'''


def powershell_template():
    assets = "\n".join(f'  @{{ "artifact_name" = "{name}" }}' for name in ZIP_NAMES)
    return f'''$platforms = @(
{assets}
)
function Invoke-DownloadFile($client, $url, $path) {{
  Copy-Item -LiteralPath $env:TEST_ARCHIVE -Destination $path -ErrorAction Stop
}}
function Download {{
  $artifact_name = $env:TEST_ASSET
  # Make a new temp dir to unpack things to
  $tmp = New-Item -ItemType Directory -Path $env:TEST_SCRATCH
  $dir_path = Join-Path $tmp.FullName $artifact_name
{harden.POWERSHELL_DOWNLOAD}

{harden.POWERSHELL_EXTRACT}
  Write-Output "extract"
}}
foreach ($url in @("first", "second")) {{
    try {{
      Download
      break
{harden.POWERSHELL_CATCH}
    }}
}}
'''


class HardenInstallersTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name)
        self.checksums = dict.fromkeys(ZIP_NAMES, DIGEST)

    def test_updates_installer_and_sidecar_entries_deterministically(self):
        installer_names = ["plumb-installer.sh", "plumb-installer.ps1"]
        for subdirectory in ("first", "second"):
            release = self.directory / subdirectory
            release.mkdir()
            (release / installer_names[0]).write_text(shell_template(self.checksums), encoding="utf-8")
            (release / installer_names[1]).write_bytes(powershell_template().replace("\n", "\r\n").encode())
            stale = {name: DIGEST for name in installer_names}
            for name in installer_names:
                sidecar = f"{name}.sha256"
                (release / sidecar).write_text(f"{DIGEST} *{name}\n", encoding="utf-8")
                stale[sidecar] = DIGEST
            manifest = release / "sha256.sum"
            manifest.write_text(
                "".join(f"{digest} *{name}\n" for name, digest in (self.checksums | stale).items()),
                encoding="utf-8",
            )
            harden.update_installers(release)
            checksums = read_checksums(manifest)
            for name in stale:
                self.assertEqual(checksums[name], sha256(release / name))
            for name in installer_names:
                self.assertEqual(read_checksums(release / f"{name}.sha256"), {name: checksums[name]})
        self.assertEqual(
            {f.name: f.read_bytes() for f in (self.directory / "first").iterdir()},
            {f.name: f.read_bytes() for f in (self.directory / "second").iterdir()},
        )

    def test_refuses_template_drift_and_mismatched_or_missing_hashes(self):
        script = shell_template(self.checksums)
        with self.assertRaisesRegex(ValueError, "Unexpected cargo-dist installer template"):
            harden.harden_shell(script.replace("no checksums to verify", "changed"), self.checksums)
        with self.assertRaisesRegex(ValueError, "differs from sha256.sum"):
            harden.harden_shell(script, self.checksums | {ZIP_NAMES[0]: "b" * 64})
        with self.assertRaisesRegex(ValueError, "Missing SHA-256"):
            harden.harden_powershell(powershell_template(), {})
        with self.assertRaisesRegex(ValueError, "Unexpected PowerShell installer archive list"):
            harden.harden_powershell(powershell_template().replace(ZIP_NAMES[0], "other.zip"), self.checksums)
        with self.assertRaisesRegex(ValueError, "Unexpected cargo-dist installer template"):
            harden.harden_powershell(powershell_template().replace(harden.POWERSHELL_EXTRACT, ""), self.checksums)

    def test_duplicate_or_invalid_checksum_is_refused(self):
        manifest = self.directory / "sha256.sum"
        for contents, message in [
            (f"{DIGEST} *{ZIP_NAMES[0]}\n" * 2, "Duplicate SHA-256"),
            (f"bad *{ZIP_NAMES[0]}\n", "Invalid SHA-256"),
        ]:
            with self.subTest(message=message):
                manifest.write_text(contents, encoding="utf-8")
                with self.assertRaisesRegex(ValueError, message):
                    read_checksums(manifest)

    @unittest.skipUnless(shutil.which("sh"), "requires a POSIX shell")
    def test_shell_rejects_missing_tool_mismatch_and_missing_checksum(self):
        shell = shutil.which("sh")
        archive = self.directory / "input.zip"
        archive.write_bytes(b"archive bytes")
        checksums = {name: sha256(archive) for name in ZIP_NAMES}
        script = self.directory / "install.sh"
        script.write_text(harden.harden_shell(shell_template(checksums), checksums), encoding="utf-8")
        tools = self.directory / "bin"
        tools.mkdir()

        def run(name):
            return subprocess.run(
                [shell, script, archive, "", name], env={"PATH": str(tools)}, capture_output=True, text=True
            )

        missing = run(ZIP_NAMES[0])
        self.assertNotEqual(missing.returncode, 0)
        self.assertIn("SHA-256 verification requires sha256sum, shasum, or openssl", missing.stderr)
        self.assertEqual(missing.stdout, "")
        for tool in ("sha256sum", "shasum", "openssl"):
            executable = shutil.which(tool)
            if not executable:
                continue
            with self.subTest(tool=tool):
                link = tools / tool
                link.symlink_to(executable)
                self.assertEqual(run(ZIP_NAMES[0]).stdout, "extract\n")
                failed = run("unknown.zip")
                self.assertIn("missing SHA-256", failed.stderr)
                self.assertEqual(failed.stdout, "")
                link.unlink()
        executable = shutil.which("sha256sum") or shutil.which("shasum") or shutil.which("openssl")
        if executable:
            (tools / Path(executable).name).symlink_to(executable)
            archive.write_bytes(b"tampered")
            mismatch = run(ZIP_NAMES[0])
            self.assertNotEqual(mismatch.returncode, 0)
            self.assertIn("SHA-256 checksum mismatch", mismatch.stderr)
            self.assertEqual(mismatch.stdout, "")

    @unittest.skipUnless(shutil.which("pwsh"), "requires PowerShell")
    def test_powershell_checks_before_extracting(self):
        archive = self.directory / "input.zip"
        archive.write_bytes(b"archive bytes")
        checksums = {name: sha256(archive) for name in ZIP_NAMES}
        script = self.directory / "install.ps1"
        script.write_text(harden.harden_powershell(powershell_template(), checksums), encoding="utf-8")

        def run(name, scratch):
            return subprocess.run(
                ["pwsh", "-NoProfile", "-NonInteractive", "-File", script],
                env=os.environ | {
                    "TEST_ASSET": name,
                    "TEST_ARCHIVE": str(archive),
                    "TEST_SCRATCH": str(self.directory / scratch),
                },
                capture_output=True,
                text=True,
            )

        accepted = run(ZIP_NAMES[0], "accepted")
        self.assertEqual(accepted.returncode, 0, accepted.stderr)
        self.assertIn("extract", accepted.stdout)
        missing = run("unknown.zip", "missing")
        self.assertNotEqual(missing.returncode, 0)
        self.assertIn("Missing SHA-256", missing.stderr)
        self.assertNotIn("extract", missing.stdout)
        archive.write_bytes(b"tampered")
        mismatch = run(ZIP_NAMES[1], "mismatch")
        self.assertNotEqual(mismatch.returncode, 0)
        self.assertIn("SHA-256 checksum mismatch", mismatch.stderr)
        self.assertNotIn("extract", mismatch.stdout)
        self.assertFalse((self.directory / "mismatch").exists())
