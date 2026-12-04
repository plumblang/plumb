#!/usr/bin/env python3
"""Stage the npm launcher and pin each platform to the verified release archives."""

import argparse
import hashlib
import json
import shutil
import tarfile
import zipfile
from pathlib import Path

from release_assets import WINDOWS_TARGETS, read_checksums, release_url, require_checksum

ROOT = Path(__file__).resolve().parents[2]
ARCHIVES = {
    "linux-x64": "plumb-x86_64-unknown-linux-musl.tar.xz",
    "linux-arm64": "plumb-aarch64-unknown-linux-musl.tar.xz",
    "darwin-x64": "plumb-x86_64-apple-darwin.tar.xz",
    "darwin-arm64": "plumb-aarch64-apple-darwin.tar.xz",
    "win32-x64": f"plumb-{WINDOWS_TARGETS['x64']}.zip",
    "win32-arm64": f"plumb-{WINDOWS_TARGETS['arm64']}.zip",
}


def binary_checksum(path):
    if path.suffix == ".zip":
        with zipfile.ZipFile(path) as package, package.open("plumb.exe") as binary:
            return hashlib.file_digest(binary, "sha256").hexdigest()
    member_name = f"{path.name.removesuffix('.tar.xz')}/plumb"
    with tarfile.open(path, "r:xz") as package:
        member = package.getmember(member_name)
        if not member.isfile():
            raise ValueError(f"Expected a regular file for {member_name} in {path.name}")
        with package.extractfile(member) as binary:
            return hashlib.file_digest(binary, "sha256").hexdigest()


def stage_npm(version, source, destination):
    checksums = read_checksums(source / "sha256.sum")
    release = {
        "url": release_url(version),
        "assets": {
            platform: {
                "archive": archive,
                "sha256": require_checksum(checksums, archive),
                "binarySha256": binary_checksum(source / archive),
            }
            for platform, archive in ARCHIVES.items()
        },
    }
    shutil.copytree(ROOT / ".github/packaging/npm", destination)
    shutil.copyfile(ROOT / "LICENSE", destination / "LICENSE")
    metadata = destination / "package.json"
    package = json.loads(metadata.read_text(encoding="utf-8"))
    package["version"] = version
    metadata.write_text(json.dumps(package, indent=2) + "\n", encoding="utf-8")
    (destination / "release.json").write_text(json.dumps(release, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("version")
    parser.add_argument("release", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    try:
        stage_npm(args.version, args.release, args.destination)
    except (OSError, ValueError, KeyError, tarfile.TarError, zipfile.BadZipFile) as error:
        parser.exit(1, f"{error}\n")
