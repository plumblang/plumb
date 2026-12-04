#!/usr/bin/env python3
"""Stage package-manager manifests from the assembled release."""

import argparse
import json
import re
import subprocess
from pathlib import Path

from release_assets import REPOSITORY, WINDOWS_TARGETS, read_checksums, release_url, require_checksum

DESCRIPTION = "A strict referee for empirical and theoretical physics."
HOMEPAGE = "https://plumb-lang.sh"
LICENSE = "BSD-3-Clause"
WINGET_ID = "sprajs.plumb"
WINGET_SCHEMA = "1.6.0"


def scoop_manifest(version, checksums):
    base_url = release_url(version)
    url_pattern = release_url(version).removesuffix(version) + "$version"
    architecture = {}
    autoupdate = {}
    for scoop_arch, target in (("64bit", WINDOWS_TARGETS["x64"]), ("arm64", WINDOWS_TARGETS["arm64"])):
        name = f"plumb-{target}.zip"
        architecture[scoop_arch] = {
            "url": f"{base_url}/{name}",
            "hash": require_checksum(checksums, name),
        }
        autoupdate[scoop_arch] = {"url": f"{url_pattern}/{name}", "hash": {"url": "$url.sha256"}}
    return {
        "version": version,
        "description": DESCRIPTION,
        "homepage": HOMEPAGE,
        "license": LICENSE,
        "architecture": architecture,
        "bin": "plumb.exe",
        "checkver": {"github": REPOSITORY},
        "autoupdate": {"architecture": autoupdate},
    }


def homebrew_formula(formula, version, checksums):
    base_url = release_url(version)
    archives = dict(re.findall(r'^\s*url "([^"]+)"\n\s*sha256 "([0-9a-f]{64})"$', formula, re.M))
    expected = {
        f"{base_url}/plumb-{target}.tar.xz": require_checksum(checksums, f"plumb-{target}.tar.xz")
        for target in (
            "aarch64-apple-darwin",
            "aarch64-unknown-linux-gnu",
            "x86_64-unknown-linux-gnu",
        )
    }
    if archives != expected or f'  version "{version}"' not in formula:
        raise ValueError("Homebrew formula version, archive URLs or checksums differ from the release")
    return formula


def winget_manifests(version, checksums):
    base_url = release_url(version)
    header = f"PackageIdentifier: {WINGET_ID}\nPackageVersion: {version}\n"
    version_manifest = header + "DefaultLocale: en-US\nManifestType: version\n"
    locale = header + f"""PackageLocale: en-US
Publisher: Plumb contributors
PublisherUrl: {REPOSITORY}
PackageName: Plumb
PackageUrl: {HOMEPAGE}
License: {LICENSE}
LicenseUrl: {REPOSITORY}/blob/v{version}/LICENSE
ShortDescription: {DESCRIPTION}
ReleaseNotesUrl: {REPOSITORY}/releases/tag/v{version}
ManifestType: defaultLocale
"""
    installer = header + """InstallerType: wix
Scope: machine
Commands:
- plumb
Installers:
"""
    for arch, target in WINDOWS_TARGETS.items():
        name = f"plumb-{target}.msi"
        installer += f"""- Architecture: {arch}
  InstallerUrl: {base_url}/{name}
  InstallerSha256: {require_checksum(checksums, name).upper()}
"""
    installer += "ManifestType: installer\n"
    return {
        f"{WINGET_ID}.yaml": version_manifest + f"ManifestVersion: {WINGET_SCHEMA}\n",
        f"{WINGET_ID}.locale.en-US.yaml": locale + f"ManifestVersion: {WINGET_SCHEMA}\n",
        f"{WINGET_ID}.installer.yaml": installer + f"ManifestVersion: {WINGET_SCHEMA}\n",
    }


def stage_manifests(version, release, destination):
    checksums = read_checksums(release / "sha256.sum")
    scoop = scoop_manifest(version, checksums)
    for target in WINDOWS_TARGETS.values():
        archive = f"plumb-{target}.zip"
        if read_checksums(release / f"{archive}.sha256") != {archive: checksums[archive]}:
            raise ValueError(f"Scoop autoupdate sidecar disagrees with sha256.sum for {archive}")
    winget = winget_manifests(version, checksums)
    formula_file = release / "plumb.rb"
    formula = homebrew_formula(formula_file.read_text(encoding="utf-8"), version, checksums)
    subprocess.run(["ruby", "-c"], input=formula, text=True, check=True)

    (destination / "scoop").mkdir(parents=True)
    (destination / "scoop/plumb.json").write_text(json.dumps(scoop, indent=2) + "\n", encoding="utf-8")
    (destination / "homebrew").mkdir()
    (destination / "homebrew/plumb.rb").write_text(formula, encoding="utf-8")
    (destination / "winget").mkdir()
    for name, manifest in winget.items():
        (destination / "winget" / name).write_text(manifest, encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("version")
    parser.add_argument("release", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    try:
        stage_manifests(args.version, args.release, args.destination)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")
