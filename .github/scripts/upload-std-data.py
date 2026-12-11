#!/usr/bin/env python3
"""Upload content-addressed std/lock.json artifacts to Cloudflare R2 (append-only)."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import datetime as dt
import hashlib
import hmac
import http.client
import json
import os
from pathlib import Path
import re
import ssl
import sys
import urllib.parse
import xml.etree.ElementTree as ET

SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
CACHE_CONTROL = "public, max-age=31536000, immutable"
CONTENT_TYPE = "application/octet-stream"
LOCK_SCHEMA = "plumb.lock/v1"


def parse_json_strict(raw: bytes, label: str) -> dict:
    def no_dups(pairs):
        obj = {}
        for k, v in pairs:
            if k in obj:
                raise ValueError(f"Duplicate JSON key {k!r} in {label}")
            obj[k] = v
        return obj

    data = json.loads(raw.decode("utf-8"), object_pairs_hook=no_dups)
    if not isinstance(data, dict):
        raise ValueError(f"Expected JSON object in {label}")
    return data


def load_locked_artifacts(std_dir: Path, lock_path: Path) -> dict[str, tuple[Path, int, list[str]]]:
    """Return {sha256: (disk_path, byte_length, [rel_paths])} after verifying every pin on disk."""
    std_root = std_dir.resolve()
    lock = parse_json_strict(lock_path.read_bytes(), str(lock_path))
    if lock.get("schema_version") != LOCK_SCHEMA:
        raise ValueError(f"Unsupported lock schema {lock.get('schema_version')!r}")
    artifacts = lock.get("artifacts")
    if not isinstance(artifacts, dict):
        raise ValueError(f"Missing artifacts map in {lock_path}")

    by_sha: dict[str, tuple[Path, int, list[str]]] = {}
    for key, entry in sorted(artifacts.items()):
        if not isinstance(entry, dict):
            raise ValueError(f"Invalid artifact entry {key!r}")
        rel = entry.get("path")
        expected_sha = entry.get("sha256")
        expected_len = entry.get("byte_length")
        if not isinstance(rel, str) or not rel or rel.startswith("/") or ".." in Path(rel).parts:
            raise ValueError(f"Invalid artifact path {rel!r}")
        if not isinstance(expected_sha, str) or not SHA256_RE.fullmatch(expected_sha):
            raise ValueError(f"Invalid sha256 {expected_sha!r} for {rel}")
        if not isinstance(expected_len, int) or expected_len < 0:
            raise ValueError(f"Invalid byte_length {expected_len!r} for {rel}")

        disk_path = (std_root / rel).resolve()
        if not disk_path.is_relative_to(std_root) or not disk_path.is_file():
            raise ValueError(f"Missing or invalid artifact file {disk_path}")
        payload = disk_path.read_bytes()
        actual_len = len(payload)
        actual_sha = hashlib.sha256(payload).hexdigest()
        if actual_len != expected_len or actual_sha != expected_sha:
            raise ValueError(
                f"Artifact {rel} pin mismatch: expected ({expected_sha}, {expected_len} B), "
                f"got ({actual_sha}, {actual_len} B)"
            )
        if expected_sha in by_sha:
            _, prev_len, rels = by_sha[expected_sha]
            if prev_len != expected_len:
                raise ValueError(f"Conflicting lengths for {expected_sha}")
            rels.append(rel)
        else:
            by_sha[expected_sha] = (disk_path, expected_len, [rel])
    return by_sha


def _hmac_sha256(key: bytes, msg: str) -> bytes:
    return hmac.new(key, msg.encode("utf-8"), hashlib.sha256).digest()


def sign_v4(
    method: str,
    endpoint: str,
    path: str,
    query: dict[str, str],
    headers: dict[str, str],
    payload_sha256: str,
    access_key: str,
    secret_key: str,
    region: str = "auto",
    service: str = "s3",
    now: dt.datetime | None = None,
) -> tuple[str, dict[str, str]]:
    """Build AWS SigV4 signed request path+query and headers."""
    parsed = urllib.parse.urlsplit(endpoint)
    if parsed.scheme != "https" or not parsed.netloc:
        raise ValueError(f"Endpoint must be an https:// URL, got {endpoint!r}")
    now = now or dt.datetime.now(dt.timezone.utc)
    amz_date = now.strftime("%Y%m%dT%H%M%SZ")
    date_stamp = now.strftime("%Y%m%d")

    canonical_uri = urllib.parse.quote(path, safe="/-_.~")
    canonical_query = "&".join(
        f"{urllib.parse.quote(k, safe='-_.~')}={urllib.parse.quote(v, safe='-_.~')}"
        for k, v in sorted(query.items())
    )

    signed_headers_map = {
        "host": parsed.netloc,
        "x-amz-content-sha256": payload_sha256,
        "x-amz-date": amz_date,
    }
    for k, v in headers.items():
        signed_headers_map[k.lower()] = v.strip()

    sorted_keys = sorted(signed_headers_map)
    canonical_headers = "".join(f"{k}:{signed_headers_map[k]}\n" for k in sorted_keys)
    signed_headers = ";".join(sorted_keys)

    canonical_request = "\n".join(
        [
            method,
            canonical_uri,
            canonical_query,
            canonical_headers,
            signed_headers,
            payload_sha256,
        ]
    )
    scope = f"{date_stamp}/{region}/{service}/aws4_request"
    string_to_sign = "\n".join(
        [
            "AWS4-HMAC-SHA256",
            amz_date,
            scope,
            hashlib.sha256(canonical_request.encode("utf-8")).hexdigest(),
        ]
    )

    k_date = _hmac_sha256(f"AWS4{secret_key}".encode("utf-8"), date_stamp)
    k_region = _hmac_sha256(k_date, region)
    k_service = _hmac_sha256(k_region, service)
    k_signing = _hmac_sha256(k_service, "aws4_request")
    signature = hmac.new(k_signing, string_to_sign.encode("utf-8"), hashlib.sha256).hexdigest()

    out_headers = dict(headers)
    out_headers["Host"] = parsed.netloc
    out_headers["x-amz-date"] = amz_date
    out_headers["x-amz-content-sha256"] = payload_sha256
    out_headers["Authorization"] = (
        f"AWS4-HMAC-SHA256 Credential={access_key}/{scope}, "
        f"SignedHeaders={signed_headers}, Signature={signature}"
    )
    target = f"{canonical_uri}?{canonical_query}" if canonical_query else canonical_uri
    return target, out_headers


class R2Client:
    def __init__(self, endpoint: str, bucket: str, access_key: str, secret_key: str) -> None:
        parsed = urllib.parse.urlsplit(endpoint)
        if parsed.scheme != "https" or not parsed.hostname:
            raise ValueError(f"Invalid R2 endpoint: {endpoint!r}")
        self.endpoint = endpoint.rstrip("/")
        self.host = parsed.hostname
        self.port = parsed.port or 443
        self.bucket = bucket
        self.access_key = access_key
        self.secret_key = secret_key
        self.ssl_ctx = ssl.create_default_context()

    def _request(
        self,
        method: str,
        path: str,
        query: dict[str, str] | None = None,
        headers: dict[str, str] | None = None,
        body: bytes = b"",
        payload_sha256: str | None = None,
    ) -> tuple[int, bytes]:
        sha = payload_sha256 or hashlib.sha256(body).hexdigest()
        target, signed_headers = sign_v4(
            method=method,
            endpoint=self.endpoint,
            path=path,
            query=query or {},
            headers=headers or {},
            payload_sha256=sha,
            access_key=self.access_key,
            secret_key=self.secret_key,
        )
        conn = http.client.HTTPSConnection(self.host, self.port, context=self.ssl_ctx, timeout=60)
        try:
            conn.request(method, target, body=body, headers=signed_headers)
            resp = conn.getresponse()
            data = resp.read()
            return resp.status, data
        finally:
            conn.close()

    def list_sha256_objects(self) -> dict[str, int]:
        """Return {sha256_hex: size} for every object under sha256/ in the bucket."""
        existing: dict[str, int] = {}
        token: str | None = None
        while True:
            query = {"list-type": "2", "prefix": "sha256/"}
            if token:
                query["continuation-token"] = token
            status, body = self._request("GET", f"/{self.bucket}", query=query)
            if status != 200:
                raise RuntimeError(f"ListObjectsV2 failed ({status}): {body[:400]!r}")
            root = ET.fromstring(body)
            ns = ""
            if root.tag.startswith("{"):
                ns = root.tag.split("}", 1)[0] + "}"
            for item in root.findall(f"{ns}Contents"):
                key = item.findtext(f"{ns}Key", "")
                size_text = item.findtext(f"{ns}Size", "0")
                if key.startswith("sha256/"):
                    digest = key.removeprefix("sha256/")
                    if SHA256_RE.fullmatch(digest):
                        existing[digest] = int(size_text)
            truncated = root.findtext(f"{ns}IsTruncated", "false").lower() == "true"
            token = root.findtext(f"{ns}NextContinuationToken")
            if not truncated or not token:
                break
        return existing

    def put_blob(self, sha256_hex: str, payload: bytes) -> None:
        headers = {
            "Cache-Control": CACHE_CONTROL,
            "Content-Type": CONTENT_TYPE,
            "Content-Length": str(len(payload)),
        }
        status, body = self._request(
            "PUT",
            f"/{self.bucket}/sha256/{sha256_hex}",
            headers=headers,
            body=payload,
            payload_sha256=sha256_hex,
        )
        if status not in (200, 201):
            raise RuntimeError(f"PUT sha256/{sha256_hex} failed ({status}): {body[:400]!r}")


def resolve_config(args: argparse.Namespace) -> tuple[str, str, str, str]:
    account_id = os.environ.get("R2_ACCOUNT_ID", "").strip()
    endpoint = os.environ.get("R2_ENDPOINT", "").strip()
    if not endpoint and account_id:
        endpoint = f"https://{account_id}.r2.cloudflarestorage.com"
    bucket = (args.bucket or os.environ.get("R2_BUCKET", "")).strip()
    access_key = os.environ.get("R2_ACCESS_KEY_ID", "").strip()
    secret_key = os.environ.get("R2_SECRET_ACCESS_KEY", "").strip()
    missing = [
        name
        for name, val in [
            ("R2_ENDPOINT or R2_ACCOUNT_ID", endpoint),
            ("R2_BUCKET", bucket),
            ("R2_ACCESS_KEY_ID", access_key),
            ("R2_SECRET_ACCESS_KEY", secret_key),
        ]
        if not val
    ]
    if missing:
        raise ValueError("Missing required R2 environment variables: " + ", ".join(missing))
    return endpoint, bucket, access_key, secret_key


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--std-dir", type=Path, default=Path("std"))
    parser.add_argument("--lock", type=Path, default=None)
    parser.add_argument("--bucket", default=None)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--dry-run", action="store_true")
    args = parser.parse_args(argv)

    lock_path = args.lock or (args.std_dir / "lock.json")
    blobs = load_locked_artifacts(args.std_dir, lock_path)
    total_bytes = sum(size for _, size, _ in blobs.values())
    print(f"Verified {len(blobs)} unique blobs ({total_bytes:,} bytes) from {lock_path}")

    endpoint, bucket, access_key, secret_key = resolve_config(args)
    client = R2Client(endpoint, bucket, access_key, secret_key)
    existing = client.list_sha256_objects()

    to_upload = [
        (sha, disk_path, size)
        for sha, (disk_path, size, _) in sorted(blobs.items())
        if existing.get(sha) != size
    ]
    skipped = len(blobs) - len(to_upload)
    upload_bytes = sum(size for _, _, size in to_upload)
    print(
        f"Bucket {bucket}: {skipped} already present, {len(to_upload)} to upload ({upload_bytes:,} bytes)"
    )

    if args.dry_run or not to_upload:
        return 0

    def upload_one(item: tuple[str, Path, int]) -> tuple[str, int]:
        sha, disk_path, size = item
        client.put_blob(sha, disk_path.read_bytes())
        return sha, size

    uploaded = 0
    with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        futures = [pool.submit(upload_one, item) for item in to_upload]
        for fut in as_completed(futures):
            fut.result()
            uploaded += 1
    print(f"Uploaded {uploaded} blobs ({upload_bytes:,} bytes) to {bucket}/sha256/")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as exc:
        print(f"error: {exc}", file=sys.stderr)
        raise SystemExit(1) from None
