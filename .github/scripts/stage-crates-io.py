#!/usr/bin/env python3
"""Package the committed Plumb sources under the crates.io name plumb-lang."""

import argparse
import os
import re
import subprocess
import tarfile
import tempfile
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def stage_package(directory):
    manifest_path = directory / "Cargo.toml"
    manifest = manifest_path.read_text(encoding="utf-8")
    metadata = tomllib.loads(manifest)
    inherited = metadata.get("workspace", {}).get("package", {})

    def field(key):
        value = metadata["package"].get(key)
        return inherited.get(key) if isinstance(value, dict) and value.get("workspace") else value

    if (
        metadata["package"]["name"] != "plumb"
        or field("publish") is not False
        or metadata["lib"]["name"] != "plumb"
        or not any(binary["name"] == "plumb" for binary in metadata["bin"])
    ):
        raise ValueError("Unexpected Plumb package, library, or binary metadata")

    package_section = re.search(r"^\[package\]\n.*?(?=^\[|\Z)", manifest, re.M | re.S)
    if not package_section:
        raise ValueError("Could not locate the Cargo package section")
    package = package_section[0]
    renamed, name_count = re.subn(r'^name = "plumb"$', 'name = "plumb-lang"', package, flags=re.M)
    publishable, publish_count = re.subn(
        r"^publish(?:\.workspace = true| = false)$", "publish = true", renamed, flags=re.M
    )
    lock_path = directory / "Cargo.lock"
    lock = lock_path.read_text(encoding="utf-8")
    version = re.escape(field("version"))
    renamed_lock, lock_count = re.subn(
        rf'(\[\[package\]\]\nname = ")plumb("\nversion = "{version}"\n)',
        r"\g<1>plumb-lang\2",
        lock,
    )
    if (name_count, publish_count, lock_count) != (1, 1, 1):
        raise ValueError("Expected one package name, publish flag, and lockfile entry")
    manifest_path.write_text(
        manifest[:package_section.start()] + publishable + manifest[package_section.end():],
        encoding="utf-8",
    )
    lock_path.write_text(renamed_lock, encoding="utf-8")


def package(publish, no_verify=False):
    if publish and not os.environ.get("CARGO_REGISTRY_TOKEN"):
        raise ValueError("Set the CARGO_REGISTRY_TOKEN repository secret for crates.io")
    with tempfile.TemporaryDirectory(prefix="plumb-crates-") as tmp:
        directory = Path(tmp)
        archive = directory / "tracked.tar"
        source = directory / "source"
        subprocess.run(["git", "archive", "--output", archive, "HEAD"], cwd=ROOT, check=True)
        with tarfile.open(archive) as sources:
            sources.extractall(source, filter="data")
        stage_package(source)
        if publish:
            command = ["cargo", "publish", "--locked"]
            if no_verify:
                command.append("--no-verify")
        else:
            command = ["cargo", "package", "--locked", "--allow-dirty"]
        subprocess.run(command, cwd=source, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publish", action="store_true")
    parser.add_argument("--no-verify", action="store_true")
    args = parser.parse_args()
    try:
        package(args.publish, no_verify=args.no_verify)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")
