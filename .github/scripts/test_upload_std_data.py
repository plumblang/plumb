"""Tests for upload-std-data.py."""

from __future__ import annotations

import datetime as dt
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

SCRIPT = Path(__file__).with_name("upload-std-data.py")
SPEC = importlib.util.spec_from_file_location("upload_std_data", SCRIPT)
assert SPEC and SPEC.loader
MOD = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MOD)


class UploadStdDataTests(unittest.TestCase):
    def test_load_locked_artifacts_verifies_and_deduplicates(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            std = Path(tmp) / "std"
            (std / "data").mkdir(parents=True)
            payload = b"hello,plumb\n"
            sha = hashlib.sha256(payload).hexdigest()
            (std / "data" / "a.csv").write_bytes(payload)
            (std / "data" / "b.csv").write_bytes(payload)
            lock = {
                "schema_version": "plumb.lock/v1",
                "modules": {},
                "artifacts": {
                    "data/a.csv": {"path": "data/a.csv", "sha256": sha, "byte_length": len(payload)},
                    "data/b.csv": {"path": "data/b.csv", "sha256": sha, "byte_length": len(payload)},
                },
            }
            lock_path = std / "lock.json"
            lock_path.write_text(json.dumps(lock), encoding="utf-8")

            blobs = MOD.load_locked_artifacts(std, lock_path)
            self.assertEqual(list(blobs.keys()), [sha])
            _, size, rels = blobs[sha]
            self.assertEqual(size, len(payload))
            self.assertEqual(rels, ["data/a.csv", "data/b.csv"])

    def test_load_locked_artifacts_rejects_hash_mismatch_and_traversal(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            std = Path(tmp) / "std"
            (std / "data").mkdir(parents=True)
            (std / "data" / "a.csv").write_bytes(b"actual")
            lock_path = std / "lock.json"

            bad_hash = {
                "schema_version": "plumb.lock/v1",
                "modules": {},
                "artifacts": {
                    "data/a.csv": {
                        "path": "data/a.csv",
                        "sha256": "0" * 64,
                        "byte_length": 6,
                    }
                },
            }
            lock_path.write_text(json.dumps(bad_hash), encoding="utf-8")
            with self.assertRaises(ValueError):
                MOD.load_locked_artifacts(std, lock_path)

            bad_path = {
                "schema_version": "plumb.lock/v1",
                "modules": {},
                "artifacts": {
                    "escape": {
                        "path": "../secret",
                        "sha256": "0" * 64,
                        "byte_length": 1,
                    }
                },
            }
            lock_path.write_text(json.dumps(bad_path), encoding="utf-8")
            with self.assertRaises(ValueError):
                MOD.load_locked_artifacts(std, lock_path)

    def test_sign_v4_deterministic_and_rejects_http(self) -> None:
        now = dt.datetime(2026, 12, 11, 14, 0, 0, tzinfo=dt.timezone.utc)
        target, headers = MOD.sign_v4(
            method="GET",
            endpoint="https://acct.r2.cloudflarestorage.com",
            path="/plumb-data",
            query={"prefix": "sha256/", "list-type": "2"},
            headers={},
            payload_sha256=hashlib.sha256(b"").hexdigest(),
            access_key="AKIAEXAMPLE",
            secret_key="SECRETEXAMPLE",
            now=now,
        )
        self.assertEqual(target, "/plumb-data?list-type=2&prefix=sha256%2F")
        self.assertEqual(headers["x-amz-date"], "20261211T140000Z")
        self.assertTrue(headers["Authorization"].startswith("AWS4-HMAC-SHA256 Credential=AKIAEXAMPLE/20261211/auto/s3/aws4_request"))

        with self.assertRaises(ValueError):
            MOD.sign_v4(
                method="GET",
                endpoint="http://insecure.example",
                path="/plumb-data",
                query={},
                headers={},
                payload_sha256=hashlib.sha256(b"").hexdigest(),
                access_key="a",
                secret_key="b",
                now=now,
            )


if __name__ == "__main__":
    unittest.main()
