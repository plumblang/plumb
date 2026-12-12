"""Exchange the MuLan library and compare evidence across independently built CLIs."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


PILOT = Path(__file__).resolve().parents[2] / "examples/particle/muon_decay"
CASES = {
    "near_rate": ("consistent", "agreement"),
    "fast_rate": ("contradicted", "conflict"),
    "unspecified_shape": ("incomplete", "undetermined"),
}
PINS = ("workspace_lock_sha256", "std_lock_sha256", "inputs_sha256", "ir_sha256", "body_sha256")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def transfer(binary, bundle, pack, tmp):
    def run(root, *args, expected=0):
        proc = subprocess.run(
            [binary, "--offline", "--json", *args], cwd=root,
            env=env, capture_output=True, text=True,
        )
        if proc.returncode != expected:
            raise RuntimeError(f"{args} returned {proc.returncode}\n{proc.stdout}\n{proc.stderr}")
        return json.loads(proc.stdout)

    env = {**os.environ, "PLUMB_DATA_NO_LOCAL": "1", "PLUMB_CACHE_DIR": str(tmp / "cache"),
           "PLUMB_RESULT_CACHE_DIR": str(tmp / "results")}
    env.pop("PLUMB_STD_DATA_DIR", None)
    tar = bundle / "mulan.tar"
    if pack:
        bundle.mkdir()
        run(PILOT, "library", "pack", "mulan", "--out", tar)
    pin = digest(tar)
    print("mulan.tar", pin)
    study = tmp / "recipient"
    study.mkdir()
    run(study, "library", "add", "mulan", tar, "--sha256", pin)
    for name in ("referee.plumb", "rates.plumb"):
        assert not (study / name).exists()
        shutil.copyfile(PILOT / name, study / name)
    run(study, "lock", "--review-libraries")
    assert (PILOT / "plumb.lock").read_bytes() == (study / "plumb.lock").read_bytes()
    copy = tmp / "recipient.tar"
    run(study, "library", "pack", "mulan", "--out", copy)
    assert digest(copy) == pin
    for theory, expected in CASES.items():
        def audit(root, destination):
            run(root, "audit", "rates.plumb", "--locked", "--no-cache",
                "--theory", theory, "--scope", "muon.decay", "--out", destination)

        original = bundle / theory
        if pack:
            audit(PILOT, original)
        local = tmp / theory
        audit(study, local)
        recorded = run(study, "show", original / "receipt.json")
        current = run(study, "show", local / "receipt.json")
        summary = current["body"]["audit_summary"]
        assert (summary["status"], summary["empirical"]) == expected
        assert recorded["body"] == current["body"], theory
        before, after = recorded["envelope"], current["envelope"]
        assert before["build_id"] == after["build_id"]
        for key in PINS:
            assert before[key] == after[key], (theory, key)
        assert after["compiler_sha256"] == digest(binary)
        args = ("--target", "rates.plumb")
        assert run(study, "replay", local, *args)["status"] == "reproduced"
        if before["compiler_sha256"] != after["compiler_sha256"]:
            refusal = run(study, "replay", original, *args, expected=2)
            assert "replay compiler_sha256 mismatch" in refusal["message"], refusal
            print("Different executable verified. Strict replay refused.")
        print(theory, *expected, after["body_sha256"])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization to check every assertion.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("--pack", action="store_true", help="create the bundle before checking it")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        transfer(args.binary.resolve(), args.bundle.resolve(), args.pack, Path(tmp))
