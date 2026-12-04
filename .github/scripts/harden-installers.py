#!/usr/bin/env python3
"""Enforce SHA-256 in the shell and PowerShell installers built by cargo-dist."""

import argparse
import re
from pathlib import Path

from release_assets import CHECKSUM_LINE, WINDOWS_TARGETS, read_checksums, require_checksum, sha256

SHELL_CHECK = """        if [ -n "${_checksum_style:-}" ]; then
            verify_checksum "$_file" "$_checksum_style" "$_checksum_value"
        else
            say "no checksums to verify" 1>&2
        fi"""
SHELL_REQUIRED = """        # Plumb requires SHA-256 before extraction.
        verify_checksum "$_file" "$_checksum_style" "$_checksum_value" || return 1"""
SHELL_FUNCTION = """verify_checksum() {
    local _file="$1"
    local _checksum_style="$2"
    local _checksum_value="$3"
    local _output _calculated_checksum

    if [ "$_checksum_style" != sha256 ] || [ "${#_checksum_value}" -ne 64 ]; then
        err "missing SHA-256 checksum for $_file"
    fi

    if check_cmd sha256sum; then
        _output="$(sha256sum < "$_file")" || err "sha256sum failed for $_file"
        _calculated_checksum="${_output%% *}"
    elif check_cmd shasum; then
        _output="$(shasum -a 256 < "$_file")" || err "shasum failed for $_file"
        _calculated_checksum="${_output%% *}"
    elif check_cmd openssl; then
        _output="$(openssl dgst -sha256 < "$_file")" || err "openssl failed for $_file"
        _calculated_checksum="${_output##* }"
    else
        err "SHA-256 verification requires sha256sum, shasum, or openssl"
    fi
    if [ "$_calculated_checksum" != "$_checksum_value" ]; then
        err "SHA-256 checksum mismatch for $_file (expected $_checksum_value, got $_calculated_checksum)"
    fi
}"""
SHELL_ARCHIVE = re.compile(
    r'^        "(plumb-[a-z0-9_-]+\.(?:tar\.xz|zip))"\)\n'
    r'\s+_arch="[^"]+"\n\s+_zip_ext="[^"]+"\n'
    r'\s+_checksum_style="sha256"\n\s+_checksum_value="([0-9a-f]{64})"', re.M
)
POWERSHELL_DOWNLOAD = '  Invoke-DownloadFile -client $wc -url $url -path $dir_path'
POWERSHELL_EXTRACT = '  Write-Verbose "Unpacking to $tmp"'
POWERSHELL_CATCH = '    } catch {\n      Write-Information "failed to download from $url"'


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"Unexpected cargo-dist installer template near {old.splitlines()[0]!r}")
    return text.replace(old, new, 1)


def harden_shell(script, checksums):
    if re.search(r'_updater_name="[^"]+"', script):
        raise ValueError("Shell installer unexpectedly downloads an updater")
    archives = SHELL_ARCHIVE.findall(script)
    expected = {
        name for name in checksums
        if re.fullmatch(r"plumb-[a-z0-9_-]+\.(?:tar\.xz|zip)", name)
    }
    if not expected or len(archives) != len(expected) or {name for name, _ in archives} != expected:
        raise ValueError("Shell installer archive list differs from sha256.sum")
    for name, digest in archives:
        if checksums[name] != digest:
            raise ValueError(f"Shell installer SHA-256 differs from sha256.sum for {name}")
    script = replace_once(script, SHELL_CHECK, SHELL_REQUIRED)
    function = re.findall(r"^verify_checksum\(\) \{\n.*?^\}", script, re.M | re.S)
    if len(function) != 1 or "skipping sha256 checksum verification" not in function[0]:
        raise ValueError("Unexpected cargo-dist shell checksum function")
    script = replace_once(script, function[0], SHELL_FUNCTION)
    if script.count(SHELL_REQUIRED) != 1 or script.count(SHELL_FUNCTION) != 1:
        raise ValueError("Shell SHA-256 enforcement is missing")
    return script


def harden_powershell(script, checksums):
    names = {f"plumb-{target}.zip" for target in WINDOWS_TARGETS.values()}
    generated = set(re.findall(r'"artifact_name" = "([^"]+)"', script))
    if generated != names:
        raise ValueError("Unexpected PowerShell installer archive list")
    entries = "\n".join(
        f"    '{name}' = '{require_checksum(checksums, name)}'" for name in sorted(names)
    )
    lookup = f"""  # Plumb requires SHA-256 before extraction.
  $archive_checksums = @{{
{entries}
  }}
  $expected_checksum = $archive_checksums[$artifact_name]
  if ($expected_checksum -notmatch '^[0-9a-f]{{64}}$') {{
    throw [System.Security.SecurityException]::new("Missing SHA-256 for $artifact_name")
  }}"""
    verify = """  try {
    $actual_checksum = (Get-FileHash -LiteralPath $dir_path -Algorithm SHA256 -ErrorAction Stop).Hash
    if ($actual_checksum -ne $expected_checksum) {
      throw "SHA-256 checksum mismatch for ${artifact_name}: expected $expected_checksum, got $actual_checksum"
    }
  } catch {
    Remove-Item -LiteralPath $tmp -Recurse -Force -ErrorAction SilentlyContinue
    throw [System.Security.SecurityException]::new($_.Exception.Message, $_.Exception)
  }"""
    temp_dir = "  # Make a new temp dir to unpack things to"
    script = replace_once(script, temp_dir, f"{lookup}\n\n{temp_dir}")
    script = replace_once(
        script,
        f"{POWERSHELL_DOWNLOAD}\n\n{POWERSHELL_EXTRACT}",
        f"{POWERSHELL_DOWNLOAD}\n\n{verify}\n\n{POWERSHELL_EXTRACT}",
    )
    script = replace_once(script, POWERSHELL_CATCH, """    } catch [System.Security.SecurityException] {
      throw
""" + POWERSHELL_CATCH)
    if not (
        script.index(lookup)
        < script.index(POWERSHELL_DOWNLOAD)
        < script.index(verify)
        < script.index(POWERSHELL_EXTRACT)
    ):
        raise ValueError("PowerShell SHA-256 enforcement must precede extraction")
    return script


def update_installers(directory):
    manifest = directory / "sha256.sum"
    checksums = read_checksums(manifest)
    installers = {
        directory / "plumb-installer.sh": harden_shell,
        directory / "plumb-installer.ps1": harden_powershell,
    }
    hardened = {
        path: harden(path.read_text(encoding="utf-8"), checksums)
        for path, harden in installers.items()
    }

    for path, script in hardened.items():
        path.write_text(script, encoding="utf-8", newline="\n")
        checksums[path.name] = sha256(path)
        sidecar = path.with_name(path.name + ".sha256")
        if sidecar.exists() or sidecar.name in checksums:
            sidecar.write_text(f"{checksums[path.name]} *{path.name}\n", encoding="utf-8")
            checksums[sidecar.name] = sha256(sidecar)

    def update_entry(match):
        _, separator, name = match.groups()
        return f"{checksums[name]}{separator}{name}"

    contents = manifest.read_text(encoding="utf-8")
    manifest.write_text(re.sub(rf"^{CHECKSUM_LINE.pattern}$", update_entry, contents, flags=re.M), encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    try:
        update_installers(parser.parse_args().directory)
    except (OSError, ValueError) as error:
        parser.exit(1, f"{error}\n")
