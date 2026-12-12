import json
import os
import subprocess
import tempfile
import unittest
from importlib.resources import files
from pathlib import Path
from unittest.mock import patch

import plumb


class ProtocolTests(unittest.TestCase):
    def test_refuse_malformed_responses(self):
        for line in (
            b'{"id":2,"exit_code":0,"result":{}}',
            b'{"id":true,"exit_code":0,"result":{}}',
            b'{"id":1,"exit_code":false,"result":{}}',
            b'{"id":1,"exit_code":0}',
            b'{"id":1,"exit_code":0,"result":{"x":1,"x":2}}',
            b'{"id":1,"exit_code":0,"result":{"x":NaN}}',
            b'{"id":1,"error":{}}',
            b'{"id":1,"exit_code":0,"result":{}} {}',
        ):
            with self.subTest(line=line), self.assertRaises(plumb.PlumbError):
                plumb._reply(line, 1, "check")


class NotebookTests(unittest.TestCase):
    def setUp(self):
        root = tempfile.TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.addCleanup(os.chdir, Path.cwd())
        os.chdir(root.name)
        env = patch.dict(
            os.environ,
            PLUMB_DATA_NO_LOCAL="1",
            PLUMB_DATA_MIRROR=Path.cwd().as_uri(),
            PLUMB_CACHE_DIR=str(Path.cwd() / "empty-cache"),
        )
        env.start()
        self.addCleanup(env.stop)
        self.study = Path("--trial $(touch INJECTED) Ω")
        self.study.mkdir()
        self.target = self.study / "lunar.plumb"
        self.target.write_bytes((files(plumb) / "lunar.plumb").read_bytes())

    def cli(self, *args, status=0):
        command = [os.environ.get("PLUMB_BIN", "plumb"), "--offline", "--json", *args]
        run = subprocess.run(command, capture_output=True)
        self.assertEqual(run.returncode, status, (run.stdout, run.stderr))
        return json.loads(run.stdout) if run.stdout else run.stderr.decode().strip()

    def test_controls_and_inspection(self):
        path = self.target
        self.assertEqual(plumb.experiments(path), self.cli("experiments", "--", path))
        with plumb.serve() as session:
            for case, status in (
                ("constant", "consistent"),
                ("rapid", "contradicted"),
                ("unconditioned", "incomplete"),
            ):
                report = session.audit(path, case=case)
                self.assertEqual(report, self.cli("audit", "--case", case, "--", path))
                self.assertEqual(report["audit_summary"]["status"], status)
            finding = report["findings"]["std.gravity.lunar_ranging::secular_drift"]
            self.assertEqual(
                finding["disposition"]["reason"], "incompatible_conditioning"
            )
            for method in ("goals", "axioms"):
                self.assertEqual(
                    session.request(method, target=path, case="unconditioned"),
                    self.cli(method, "--case", "unconditioned", "--", path),
                )
            self.assertIsNone(session.request("invalidate"))
        scope = "std.gravity.lunar_ranging"
        self.assertEqual(
            plumb.audit(path, theory="drift", scope=scope),
            self.cli("audit", "--theory", "drift", "--scope", scope, "--", path),
        )
        self.assertFalse(Path("INJECTED").exists())

    def test_data_check_receipt_and_diagnostic(self):
        self.cli("init", "--template", "data", "readings")
        path = Path("readings/main.plumb")
        report = plumb.check(path)
        self.assertEqual(report, self.cli("check", path))
        self.assertTrue(report["expectations"]["lengths_agree"])
        with plumb.serve() as session:
            out = Path("my evidence")
            receipt = session.check(path, out=out)
            self.assertEqual(receipt, self.cli("show", out / "receipt.json"))
            self.assertTrue((out / "report.md").is_file())
            child = session.check(path, parent=out / "receipt.json")
            self.assertEqual(
                child["envelope"]["predecessor_attempt_id"],
                receipt["envelope"]["attempt_id"],
            )
            path.write_text("claim broken: 1 m == 1 s\n  by exact_rational\n")
            with self.assertRaises(plumb.PlumbError) as caught:
                session.check(path, out="invalid")
            err = caught.exception
            self.assertEqual(err.exit_code, 2)
            self.assertEqual(err.result, self.cli("check", path, status=2))
            self.assertEqual(
                err.result, json.loads(Path("invalid/diagnostics.json").read_bytes())
            )
            self.assertTrue(err.diagnostics[0]["code"].startswith("P"))

    def test_failures_preserve_policy_report_and_session(self):
        path = self.target
        with plumb.serve() as session:
            with self.assertRaises(plumb.PlumbError) as denied:
                session.audit(path, case="rapid", deny=["conflict"])
            self.assertEqual(denied.exception.exit_code, 1)
            self.assertEqual(
                denied.exception.result,
                self.cli(
                    "audit",
                    "--deny",
                    "conflict",
                    "--case",
                    "rapid",
                    "--",
                    path,
                    status=1,
                ),
            )
            for options in ({"scope": "other"}, {"scopes": "typo"}):
                with self.assertRaises(plumb.PlumbError) as invalid:
                    session.audit(path, case="constant", **options)
                self.assertEqual(invalid.exception.code, "invalid_params")
                self.assertIsNone(invalid.exception.exit_code)
            with self.assertRaises(plumb.PlumbError) as io_error:
                session.audit(path, case="constant", out=path / "impossible")
            self.assertEqual(io_error.exception.exit_code, 3)
            self.assertIsNone(io_error.exception.result)
            with self.assertRaises(plumb.PlumbError) as unknown:
                session.request("unknown_method")
            self.assertEqual(unknown.exception.code, "invalid_request")
            self.assertEqual(session.audit(path, case="rapid"), denied.exception.result)

    def test_locked_validation_and_stale_pin(self):
        self.cli("lock", "--", self.study)
        self.assertEqual(
            plumb.validate(self.study), self.cli("validate", "--", self.study)
        )
        with self.target.open("a") as source:
            source.write("-- changed\n")
        with self.assertRaises(plumb.PlumbError) as caught:
            plumb.validate(self.study)
        self.assertEqual(caught.exception.exit_code, 2)
        self.assertEqual(
            str(caught.exception), self.cli("validate", "--", self.study, status=2)
        )

    def test_missing_data_stays_offline(self):
        self.target.write_text("import std.cosmology.lss.desi_dr2_bao\n")
        with self.assertRaises(plumb.PlumbError) as caught:
            plumb.check(self.target)
        self.assertIn("offline", str(caught.exception))
        self.assertIn("plumb data fetch", str(caught.exception))
