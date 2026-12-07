#!/usr/bin/env python3
"""Compute or apply Plumb release versions (0.x.y, major pinned to 0)."""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CARGO_TOML = ROOT / "Cargo.toml"
CARGO_LOCK = ROOT / "Cargo.lock"

SEMVER_RE = re.compile(r"^(0)\.([0-9]+)\.([0-9]+)$")
PACKAGE_VERSION_RE = re.compile(
    r'(\[workspace\.package\][^\[]*?^version\s*=\s*")([^"]+)(")',
    re.MULTILINE | re.DOTALL,
)
LOCK_PLUMB_VERSION_RE = re.compile(
    r'(\[\[package\]\]\r?\nname\s*=\s*"plumb(?:-[a-z]+)?"\r?\nversion\s*=\s*")([^"]+)("\r?\n(?!source))',
)


def workspace_packages() -> int:
    return 1 + len(list((ROOT / "crates").glob("*/Cargo.toml")))


def read_current_version() -> str:
    text = CARGO_TOML.read_text(encoding="utf-8")
    match = PACKAGE_VERSION_RE.search(text)
    if not match:
        sys.exit("Could not find [workspace.package] version in Cargo.toml")
    return match.group(2)


def compute_next(bump: str) -> str:
    current = read_current_version()
    match = SEMVER_RE.match(current)
    if not match:
        sys.exit(
            f"Unsupported Cargo.toml version {current!r}: expected 0.<minor>.<patch>"
        )
    minor = int(match.group(2))
    patch = int(match.group(3))
    if bump == "patch":
        return f"0.{minor}.{patch + 1}"
    if bump == "minor":
        return f"0.{minor + 1}.0"
    sys.exit(f"Unsupported bump {bump!r}: expected 'patch' or 'minor'")


def set_version(version: str) -> None:
    if not SEMVER_RE.match(version) or version == "0.0.0":
        sys.exit(
            f"Refusing invalid release version {version!r}: expected 0.<minor>.<patch> (> 0.0.0)"
        )

    toml_text = CARGO_TOML.read_text(encoding="utf-8")
    new_toml, toml_count = PACKAGE_VERSION_RE.subn(
        rf"\g<1>{version}\g<3>", toml_text, count=1
    )
    if toml_count != 1:
        sys.exit(
            f"Expected 1 [workspace.package] version in Cargo.toml, replaced {toml_count}"
        )

    lock_text = CARGO_LOCK.read_text(encoding="utf-8")
    new_lock, lock_count = LOCK_PLUMB_VERSION_RE.subn(
        rf"\g<1>{version}\g<3>", lock_text
    )
    expected = workspace_packages()
    if lock_count != expected:
        sys.exit(
            f"Expected {expected} workspace package entries in Cargo.lock, replaced {lock_count}"
        )

    CARGO_TOML.write_text(new_toml, encoding="utf-8")
    CARGO_LOCK.write_text(new_lock, encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--next", choices=["patch", "minor"])
    group.add_argument("--set", dest="version")
    args = parser.parse_args()

    if args.next:
        print(compute_next(args.next))
    else:
        set_version(args.version)


if __name__ == "__main__":
    main()
