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


def endpoints(interval):
    return tuple(float(Fraction(interval[k])) for k in ("lo", "hi"))


def check_interval(interval, value, max_width):
    lo, hi = endpoints(interval)
    if not (lo <= value <= hi and hi - lo < max_width):
        raise ValueError(f"{value} vs certified [{lo}, {hi}], width limit {max_width}")


def verify(plumb):
    subprocess.run([plumb, "lock", "--check", "."], cwd=ROOT, check=True)
    full = reference("full")
    for module, name, (mean, cov, loss, dof) in [
        ("calibrator", "calibration_ladder", reference("cal")),
        ("full", "full_ladder", full),
        ("stacked", "pinned_ladder", full),
    ]:
        result = subprocess.check_output([plumb, "--json", "check", module + ".plumb"], cwd=ROOT)
        report = json.loads(result)
        if not all(report["expectations"].values()):
            raise ValueError(f"Unmet Plumb expectation in {module}")
        factor = report["emitted"][name]
        if name == "calibration_ladder":
            summary_dir = ROOT.parents[1] / "std" / "data"
            table = json.loads((summary_dir / "shoes_calibrator_mb.table.json").read_text())
            matrix = json.loads((summary_dir / "shoes_calibrator_mb.cov.json").read_text())
            check_interval(factor["mean"][0], float(table["rows"][0]["values"]["value"]), 0.0005)
            check_interval(factor["cov_stat"][0][0], float(matrix["entries"][0][0]), 2e-8)
        for interval, value in zip(factor["mean"], mean, strict=True):
            check_interval(interval, value, 0.0005)
        for intervals, values in zip(factor["cov_stat"], cov, strict=True):
            for interval, value in zip(intervals, values, strict=True):
                check_interval(interval, value, 2e-8)
        if module == "stacked":
            anchor = report["emitted"]["mw_anchor"]
            # The pinned fit reports the new residual cost and records the
            # independent upstream constant separately.
            loss -= endpoints(anchor["chi2_min"])[0]
            dof -= anchor["dof"]
        check_interval(factor["chi2_min"], loss, 0.01)
        if factor["dof"] != dof:
            raise ValueError(f"{name}: expected {dof} degrees of freedom")
        print(name, "M_B (mag)", mean[0], "variance (mag²)", cov[0, 0],
              "chi²", loss, "dof", dof)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plumb", default="plumb")
    verify(parser.parse_args().plumb)
