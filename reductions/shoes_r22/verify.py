"""Check the locked native fits against an independent whitened SVD solve."""

import argparse
import json
import subprocess
from fractions import Fraction
from pathlib import Path

import numpy as np
from astropy.io import fits
from scipy.linalg import cholesky, solve_triangular, svd


ROOT = Path(__file__).resolve().parent


def reference(tag):
    y, design, cov = [fits.getdata(ROOT / "data" / f"{tag}_{k}.fits").astype(float)
                      for k in "ylc"]
    if tag == "mw":
        if not np.array_equal(design, [[1, 1]]) or not np.array_equal(cov, np.diag(cov.diagonal())):
            raise ValueError("Unexpected two-row Milky Way anchor model")
        observations = [Fraction(value) for value in y]
        weights = [1 / Fraction(value) for value in cov.diagonal()]
        variance = 1 / sum(weights)
        mean = variance * sum(w * value for w, value in zip(weights, observations, strict=True))
        loss = sum(w * (value - mean)**2 for w, value in zip(weights, observations, strict=True))
        return [mean], [[variance]], loss, 1
    lower = cholesky(cov, lower=True)
    x = solve_triangular(lower, design.T, lower=True)
    b = solve_triangular(lower, y, lower=True)
    scales = np.linalg.norm(x, axis=0)
    u, s, vh = svd(x / scales, full_matrices=False)
    inverse = (vh.T / scales[:, None]) / s
    beta = inverse @ (u.T @ b)
    view = inverse[[42]] if tag == "cal" else np.stack([inverse[42], inverse[42] - inverse[46]])
    mean = [beta[42]] if tag == "cal" else [beta[42], beta[42] - beta[46]]
    return mean, view @ view.T, np.sum((b - x @ beta) ** 2), len(y) - len(beta)


def check_interval(interval, value, max_width):
    lo, hi = (Fraction(interval[key]) for key in ("lo", "hi"))
    if not (lo <= value <= hi and hi - lo < max_width):
        raise ValueError(f"{value} vs certified [{lo}, {hi}], width limit {max_width}")


def verify(plumb):
    subprocess.run([plumb, "lock", "--check", "."], cwd=ROOT, check=True)
    full = reference("full")
    calibration = reference("cal")
    anchor = reference("mw")
    reports = {}
    for module in ("calibrator", "full", "stacked"):
        result = subprocess.check_output([plumb, "--json", "check", module + ".plumb"], cwd=ROOT)
        report = json.loads(result)
        if not all(report["expectations"].values()):
            raise ValueError(f"Unmet Plumb expectation in {module}")
        reports[module] = report["emitted"]

    for module, name, (mean, cov, loss, dof) in (
        ("calibrator", "calibration_ladder", calibration),
        ("full", "full_ladder", full),
        ("stacked", "mw_anchor", anchor),
        ("stacked", "pinned_ladder", full),
        ("stacked", "pinned_calibration", calibration),
    ):
        factor = reports[module][name]
        if name in ("calibration_ladder", "pinned_calibration"):
            check_summary(factor, "calibrator_mb", mean, cov)
        elif name in ("full_ladder", "pinned_ladder"):
            check_summary(factor, "r22", mean, cov)
            check_summary(factor, "mb", mean, cov, [0])
            check_summary(factor, "flow", mean, cov, [1])
        for interval, value in zip(factor["mean"], mean, strict=True):
            check_interval(interval, value, 0.0005)
        for intervals, values in zip(factor["cov_stat"], cov, strict=True):
            for interval, value in zip(intervals, values, strict=True):
                check_interval(interval, value, 2e-8)
        if name in ("pinned_ladder", "pinned_calibration"):
            loss -= float(anchor[2])
            dof -= anchor[3]
        check_interval(factor["chi2_min"], loss, 0.01)
        if factor["dof"] != dof:
            raise ValueError(f"{name}: expected {dof} degrees of freedom")
        print(name, "mean (mag)", list(map(float, mean)), "covariance (mag²)", [list(map(float, row)) for row in cov],
              "chi²", float(loss), "dof", dof)
    print("Full ladder H0 (km/s/Mpc)", 10 ** ((full[0][0] - full[0][1]) / 5))


def check_summary(factor, name, mean, cov, indices=None):
    summary_dir = ROOT.parents[1] / "std" / "data"
    table = json.loads((summary_dir / f"shoes_{name}.table.json").read_text())
    matrix = json.loads((summary_dir / f"shoes_{name}.cov.json").read_text())
    if indices is None:
        indices = list(range(len(table["rows"])))
    for i, row, covariance in zip(indices, table["rows"], matrix["entries"], strict=True):
        stored = float(row["values"]["value"])
        check_interval(factor["mean"][i], stored, 0.0005)
        np.testing.assert_allclose(stored, mean[i], rtol=0, atol=5.02e-11)
        for j, value in zip(indices, covariance, strict=True):
            stored = float(value)
            check_interval(factor["cov_stat"][i][j], stored, 2e-8)
            np.testing.assert_allclose(stored, cov[i, j], rtol=0, atol=5.02e-15)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plumb", default="plumb")
    verify(parser.parse_args().plumb)
