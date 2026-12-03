"""Compare native certificates with independent numerical references and std."""

import csv
import json
import subprocess
from fractions import Fraction

import numpy as np

from sn_staging import STD_DATA


def native_check(plumb, root, module):
    subprocess.run([plumb, "lock", "--check", "."], cwd=root, check=True)
    result = subprocess.check_output([plumb, "--json", "check", f"{module}.plumb"], cwd=root)
    report = json.loads(result)
    if not report["expectations"] or not all(report["expectations"].values()):
        raise ValueError(f"Unmet Plumb expectation in {module}")
    return report["emitted"]


def table_values(name, column="value"):
    data = json.loads((STD_DATA / name).read_text())
    return [Fraction(row["values"][column]) for row in data["rows"]]


def matrix_values(name):
    path = STD_DATA / name
    if path.suffix == ".json":
        rows = json.loads(path.read_text())["entries"]
    else:
        with path.open() as stream:
            rows = list(csv.reader(stream))
    return [[Fraction(value) for value in row] for row in rows]


def check_interval(interval, value, max_width, rounding=0):
    lo, hi = (Fraction(interval[key]) for key in ("lo", "hi"))
    if not (lo - rounding <= value <= hi + rounding and hi - lo < max_width):
        raise ValueError(f"{float(value):.16g} vs [{float(lo):.16g}, {float(hi):.16g}], "
                         f"width limit {max_width}")


def check_factor(factor, mean, cov, loss, dof, *, widths, published_mean, published_cov):
    mean_width, cov_width, loss_width = widths
    for interval, value, published in zip(factor["mean"], mean, published_mean, strict=True):
        check_interval(interval, value, mean_width, rounding=2e-13)
        check_interval(interval, published, mean_width, rounding=Fraction("5e-11"))
    for row, values, published in zip(factor["cov_stat"], cov, published_cov, strict=True):
        for interval, value, cell in zip(row, values, published, strict=True):
            check_interval(interval, value, cov_width, rounding=2e-16)
            # Compact covariance artifacts use 10 or more digits after the leading digit.
            rounding = abs(cell) * Fraction("6e-11")
            check_interval(interval, cell, cov_width, rounding=rounding)
    check_interval(factor["chi2_min"], loss, loss_width, rounding=2e-9)
    if factor["dof"] != dof:
        raise ValueError(f"Expected {dof} degrees of freedom, got {factor['dof']}")
    name = f'{factor["fit"]}.{factor["view"]}' if factor["view"] else factor["fit"]
    print(name, "mean (mag)", np.asarray(mean).tolist(),
          "covariance diagonal (mag²)", np.diag(cov).tolist(), "chi²", loss, "dof", dof)
