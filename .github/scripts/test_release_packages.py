import hashlib
import importlib
import io
import json
import os
import shutil
import subprocess
import tarfile
import tempfile
import unittest
import zipfile
from pathlib import Path

from release_assets import WINDOWS_TARGETS, release_url

crates = importlib.import_module("stage-crates-io")
packaging = importlib.import_module("stage-package-manifests")
npm = importlib.import_module("stage-npm")


class ReleasePackageTests(unittest.TestCase):
    VERSION = "0.0.42"

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name)

    def test_crate_renames_only_the_package_and_its_lock_entry(self):
        for file in ("Cargo.toml", "Cargo.lock"):
            shutil.copyfile(crates.ROOT / file, self.directory / file)
        manifest = self.directory / "Cargo.toml"
        lock = self.directory / "Cargo.lock"
        old_manifest = manifest.read_text(encoding="utf-8").replace(
            "publish.workspace = true",
            'keywords = ["physics", "verification"]\npublish.workspace = true',
            1,
        )
        manifest.write_text(old_manifest, encoding="utf-8")
        old_lock = lock.read_text(encoding="utf-8")
        crates.stage_package(self.directory)
        self.assertEqual(manifest.read_text(encoding="utf-8"),
                         old_manifest.replace('name = "plumb"', 'name = "plumb-lang"', 1)
                         .replace("publish.workspace = true", "publish = true", 1))
        self.assertEqual(lock.read_text(encoding="utf-8"),
                         old_lock.replace('name = "plumb"', 'name = "plumb-lang"', 1))

    def test_scoop_and_winget_match_the_two_windows_targets(self):
        targets = list(WINDOWS_TARGETS.values())
        zips = {f"plumb-{target}.zip": str(i) * 64 for i, target in enumerate(targets, start=1)}
        msis = {f"plumb-{target}.msi": str(i) * 64 for i, target in enumerate(targets, start=3)}
        scoop = packaging.scoop_manifest(self.VERSION, zips)
        self.assertEqual(scoop["version"], self.VERSION)
        self.assertEqual(scoop["bin"], "plumb.exe")
        for arch, target in zip(("64bit", "arm64"), targets):
            archive = f"plumb-{target}.zip"
            self.assertEqual(scoop["architecture"][arch], {
                "hash": zips[archive], "url": f"{release_url(self.VERSION)}/{archive}",
            })
            self.assertIn("v$version/", scoop["autoupdate"]["architecture"][arch]["url"])
            self.assertEqual(scoop["autoupdate"]["architecture"][arch]["hash"]["url"], "$url.sha256")
        winget = packaging.winget_manifests(self.VERSION, msis)
        self.assertEqual(len(winget), 3)
        installer = winget["sprajs.plumb.installer.yaml"]
        for arch, target in WINDOWS_TARGETS.items():
            asset = f"plumb-{target}.msi"
            self.assertIn(f"Architecture: {arch}\n  InstallerUrl: {release_url(self.VERSION)}/{asset}\n"
                          f"  InstallerSha256: {msis[asset]}", installer)
        with self.assertRaisesRegex(ValueError, "Missing SHA-256"):
            packaging.scoop_manifest(self.VERSION, {})
        with self.assertRaisesRegex(ValueError, "Missing SHA-256"):
            packaging.winget_manifests(self.VERSION, {})

    def test_homebrew_checks_hashes_and_preserves_symbol_alias_lookup(self):
        contents = [f'  version "{self.VERSION}"']
        checksums = {}
        targets = [
            "aarch64-apple-darwin",
            "aarch64-unknown-linux-gnu",
            "x86_64-unknown-linux-gnu",
        ]
        for target in targets:
            name = f"plumb-{target}.tar.xz"
            digest = hashlib.sha256(name.encode()).hexdigest()
            checksums[name] = digest
            contents += [f'  url "{release_url(self.VERSION)}/{name}"', f'  sha256 "{digest}"']
        contents += [
            "  BINARY_ALIASES = {",
            *(f'    "{target}": {{}},' for target in targets),
            "  }",
            "  def binary_aliases(target_triple)",
            "    BINARY_ALIASES[target_triple.to_sym]",
            "  end",
        ]
        formula = "\n".join(contents) + "\n"
        staged = packaging.homebrew_formula(formula, self.VERSION, checksums)
        self.assertEqual(staged, formula)
        if ruby := shutil.which("ruby"):
            program = "def version(*) = nil\ndef url(*) = nil\ndef sha256(*) = nil\n"
            program += staged + "ARGV.each { |target| puts binary_aliases(target).inspect }\n"
            result = subprocess.check_output([ruby, "-", *targets], input=program, text=True)
            self.assertEqual(result.splitlines(), ["{}"] * len(targets))
        with self.assertRaisesRegex(ValueError, "differ from the release"):
            packaging.homebrew_formula(formula.replace(digest, "a" * 64), self.VERSION, checksums)

    def test_npm_stages_the_version_and_pinned_platforms(self):
        checksums = {}
        binary = b"Plumb binary"
        source = self.directory / "release"
        source.mkdir()
        for name in npm.ARCHIVES.values():
            archive = source / name
            if name.endswith(".zip"):
                with zipfile.ZipFile(archive, "w") as package:
                    package.writestr("plumb.exe", binary)
            else:
                with tarfile.open(archive, "w:xz") as package:
                    member = tarfile.TarInfo(f"{name.removesuffix('.tar.xz')}/plumb")
                    member.size = len(binary)
                    package.addfile(member, io.BytesIO(binary))
            checksums[name] = hashlib.sha256(archive.read_bytes()).hexdigest()
        manifest = source / "sha256.sum"
        manifest.write_text(
            "".join(f"{digest} *{name}\n" for name, digest in checksums.items()), encoding="utf-8"
        )
        directory = self.directory / "npm"
        npm.stage_npm(self.VERSION, source, directory)
        package = json.loads((directory / "package.json").read_text(encoding="utf-8"))
        release = json.loads((directory / "release.json").read_text(encoding="utf-8"))
        self.assertEqual(package["version"], self.VERSION)
        self.assertEqual(set(release["assets"]), set(npm.ARCHIVES))
        for platform, archive in npm.ARCHIVES.items():
            self.assertEqual(release["assets"][platform], {
                "archive": archive,
                "sha256": checksums[archive],
                "binarySha256": hashlib.sha256(binary).hexdigest(),
            })
        (missing_archive, _) = checksums.popitem()
        manifest.write_text(
            "".join(f"{digest} *{name}\n" for name, digest in checksums.items()), encoding="utf-8"
        )
        with self.assertRaisesRegex(ValueError, f"Missing SHA-256 in sha256.sum for {missing_archive}"):
            npm.stage_npm(self.VERSION, source, directory)

    @unittest.skipUnless(shutil.which("node") and shutil.which("tar"), "requires Node and tar")
    def test_npm_verifies_before_extracting_and_forwards_exit_status(self):
        archive_name = "plumb-test.tar.xz"
        source = self.directory / "plumb-test"
        source.mkdir()
        (source / "plumb").write_text('#!/bin/sh\nprintf "%s\\n" "$1"\nexit 17\n', encoding="utf-8")
        archive = self.directory / archive_name
        subprocess.run(["tar", "-cJf", archive, "-C", self.directory, source.name], check=True)
        digest = hashlib.sha256(archive.read_bytes()).hexdigest()
        binary_digest = hashlib.sha256((source / "plumb").read_bytes()).hexdigest()
        launcher = self.directory / "plumb.cjs"
        shutil.copyfile(npm.ROOT / ".github/packaging/npm/plumb.cjs", launcher)
        release = self.directory / "release.json"
        preload = self.directory / "fetch.cjs"
        preload.write_text(
            "globalThis.fetch = async () => new Response(require('node:fs').readFileSync(process.env.TEST_ARCHIVE));\n",
            encoding="utf-8",
        )
        target = subprocess.check_output(["node", "-p", "process.platform + '-' + process.arch"], text=True).strip()
        if target.startswith("win32-"):
            self.skipTest("fixture uses a shell executable")

        def run(checksum):
            release.write_text(json.dumps({
                "url": release_url(self.VERSION),
                "assets": {target: {"archive": archive_name, "sha256": checksum, "binarySha256": binary_digest}},
            }), encoding="utf-8")
            return subprocess.run(
                ["node", "--require", preload, launcher, "argument passed"],
                env=os.environ | {"TEST_ARCHIVE": str(archive), "XDG_CACHE_HOME": str(self.directory / "cache")},
                text=True, capture_output=True,
            )

        missing = run("")
        self.assertIn("No verified release binary", missing.stderr)
        self.assertEqual(missing.returncode, 1)
        mismatch = run("a" * 64)
        self.assertIn("SHA-256 checksum mismatch", mismatch.stderr)
        self.assertEqual(mismatch.returncode, 1)
        self.assertEqual(list((self.directory / "cache/plumb-lang").iterdir()), [])
        accepted = run(digest)
        self.assertEqual(accepted.returncode, 17, accepted.stderr)
        self.assertEqual(accepted.stdout, "argument passed\n")
        archive.unlink()
        cached = run(digest)
        self.assertEqual(cached.returncode, 17, cached.stderr)
        binary = self.directory / f"cache/plumb-lang/{digest}/plumb"
        binary.write_bytes(b"tampered cached binary")
        tampered = run(digest)
        self.assertIn("SHA-256 verification failed", tampered.stderr)
        self.assertEqual(tampered.returncode, 1)
