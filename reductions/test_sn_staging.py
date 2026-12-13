"""Run from reductions with python -m unittest test_sn_staging."""

import json
from math import log10, sqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import numpy as np
from scipy.integrate import quad

from sn_staging import (
    bin_axes,
    bin_redshifts,
    check_bin_redshifts,
    design_for,
    reference_modulus,
    write_axis,
)
from sn_verify import check_axes, check_emission, check_rows, native_check


class Reductions(unittest.TestCase):
    def test_reference_uses_two_redshifts(self):
        z = np.array([0.0105, 0.54125, 1.739, 2.30])
        helio = z + np.array([-0.001, 0.0007, 0.0012, -0.003])
        actual = reference_modulus(z, helio)
        for x, h, mu in zip(z, helio, actual, strict=True):
            chi, _ = quad(
                lambda u: 1 / sqrt(0.3 * (1 + u) ** 3 + 0.7),
                0,
                x,
                epsabs=1e-14,
                epsrel=2e-14,
            )
            expected = 25 + 5 * log10(299792.458 * (1 + h) * chi / 70)
            self.assertAlmostEqual(mu, expected, delta=2e-14)
        with self.assertRaises(ValueError):
            reference_modulus(z, helio[:-1])

    def test_weighted_redshifts_and_edges(self):
        z = np.array([0.125, 0.25, 0.5, 0.625])
        w = np.array([3, 1, 2, 2])
        design = design_for(z, [0.1, 0.5, 1.0], ["low", "high"])
        expected = [0.15625, 0.5625]
        for idx in (np.arange(4), np.array([1, 3, 0, 2])):
            np.testing.assert_array_equal(
                bin_redshifts(z[idx], design[idx], w[idx]), expected
            )
        axes = [
            dict(id="lo", coordinate="z=0.15625000"),
            dict(id="hi", coordinate="z=0.56250000"),
        ]
        check_bin_redshifts(axes, expected)
        with self.assertRaises(ValueError):
            check_bin_redshifts(axes, expected[::-1])
        for bad in ([0, 0], [1, 1], [0, 2]):
            changed = design.copy()
            changed[0] = bad
            with self.assertRaises(ValueError):
                bin_redshifts(z, changed, w)
        with self.assertRaises(ValueError):
            bin_redshifts(z, design, w - 1)
        with self.assertRaises(ValueError):
            design_for(z, [0, 0.4, 0.625], ["low", "high"])
        with self.assertRaises(ValueError):
            design_for(z, [0, 0.1, 1.0], ["low", "high"])

    def test_axis_binding(self):
        with TemporaryDirectory() as work:
            path = Path(work) / "bins.json"
            for name in ("pantheon_disjoint", "dovekie_split"):
                items = bin_axes(name)
                write_axis(path, items)
                check_axes(path, items)
                emitted = [{k: row[k] for k in ("id", "role", "unit")} for row in items]
                check_emission(dict(axes=emitted), items)
                with self.assertRaises(ValueError):
                    check_emission(dict(fit="fake", axes=emitted[::-1]), items)
                for key in ("coordinate", "unit", "role", "id"):
                    write_axis(path, [{**items[0], key: ""}] + items[1:])
                    with self.assertRaises(ValueError):
                        check_axes(path, items)
            write_axis(
                path,
                [
                    dict(id=x, role="study.reading", unit="mag", coordinate="")
                    for x in ("a", "b")
                ],
            )
            check_rows(path, ["a", "b"], "study.reading")
            with self.assertRaises(ValueError):
                check_rows(path, ["b", "a"], "study.reading")

    @patch("sn_verify.subprocess.run")
    @patch("sn_verify.subprocess.check_output")
    def test_successful_command_does_not_override_a_failed_expectation(
        self, command, lock
    ):
        checks = {"fit", "refusal"}
        for reported in (
            {"fit": True},
            {"fit": True, "refusal": False},
            {"fit": True, "refusal": True, "extra": True},
        ):
            command.return_value = json.dumps(dict(expectations=reported, emitted={}))
            with self.assertRaises(ValueError):
                native_check("plumb", ".", "study", checks)
        command.return_value = json.dumps(
            dict(expectations=dict.fromkeys(checks, True), emitted={})
        )
        self.assertEqual(native_check("plumb", ".", "study", checks), {})
        lock.assert_called_with(["plumb", "lock", "--check", "."], cwd=".", check=True)
        command.assert_called_with(
            ["plumb", "--json", "check", "study.plumb", "--locked"], cwd="."
        )


if __name__ == "__main__":
    unittest.main()
