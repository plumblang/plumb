"""Read the checksum manifest shared by the release and its package channels."""

import hashlib
import re

REPOSITORY = "https://github.com/plumblang/plumb"
WINDOWS_TARGETS = {
    "x64": "x86_64-pc-windows-msvc",
    "arm64": "aarch64-pc-windows-msvc",
}
CHECKSUM_LINE = re.compile(r"([0-9a-f]{64})( [ *])([A-Za-z0-9._-]+)")
VERSION = re.compile(r"0\.(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)")


def read_checksums(path):
    checksums = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line:
            continue
        match = CHECKSUM_LINE.fullmatch(line)
        if not match:
            raise ValueError(f"Invalid SHA-256 entry in {path}: {line!r}")
        digest, _, name = match.groups()
        if name in checksums:
            raise ValueError(f"Duplicate SHA-256 entry in {path}: {name}")
        checksums[name] = digest
    if not checksums:
        raise ValueError(f"No SHA-256 entries in {path}")
    return checksums


def sha256(path):
    with path.open("rb") as artifact:
        return hashlib.file_digest(artifact, "sha256").hexdigest()


def require_checksum(checksums, name):
    try:
        return checksums[name]
    except KeyError:
        raise ValueError(f"Missing SHA-256 in sha256.sum for {name}") from None


def release_url(version):
    if not VERSION.fullmatch(version) or version == "0.0.0":
        raise ValueError(f"Invalid release version: {version!r}")
    return f"{REPOSITORY}/releases/download/v{version}"
