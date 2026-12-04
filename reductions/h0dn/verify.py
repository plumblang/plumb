"""Verify the native V00 factor against two numerical GLS references and std."""

import argparse
import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.linalg import cholesky, solve_triangular, svd

from prepare import ROOT, load_network, range_basis

sys.path.insert(0, str(ROOT.parent))
from sn_staging import bin_axes
from sn_verify import check_interval, matrix_values, table_values


def fit_whitened(y, design):
    u, singular, vh = svd(design, full_matrices=False)
    if np.count_nonzero(singular > 1e-10) != 64:
        raise ValueError("Unexpected H0DN design rank")
    inverse = vh.T / singular
    q = inverse @ (u.T @ y)
    residual = y - design @ q
    return q, inverse @ inverse.T, float(residual @ residual)


def check_sources(cache, data):
    eq = load_network(cache, check_flow=True)
    basis, _, rectangles = range_basis(eq["eq_descr"])
    y, design, cov = eq["yval"], eq["coeffs"].copy(), eq["covar"]
    design[:, eq["ihub"]] /= 5
    for name, expected in (("basis", basis), ("design", design.T), ("covariance", cov)):
        np.testing.assert_array_equal(np.loadtxt(data / f"{name}.csv", delimiter=","), expected)

    rows = json.loads((data / "response.json").read_text())["rows"]
    exact = [Fraction(row["values"]["value"]) for row in rows]
    np.testing.assert_array_equal(np.array(exact, dtype=float), y)

    null = np.zeros((72, 255), dtype=int)
    for i, (a, b, c, d) in enumerate(rectangles):
        null[i, [a, b, c, d]] = [1, -1, -1, 1]
    np.testing.assert_array_equal(null @ basis, 0)
    np.testing.assert_array_equal(null @ design, 0)
    contrasts = [exact[a] - exact[b] - exact[c] + exact[d] for a, b, c, d in rectangles]
    if sum(value != 0 for value in contrasts) != 65 or max(map(abs, contrasts)) != Fraction("0.151"):
        raise ValueError("Unexpected H0DN data contrasts in the M101 rectangle basis")

    # Use the release's 1e-10 mag² singular-value cutoff for this independent check.
    u, s, _ = svd(cov)
    retained = s > 1e-10
    if np.count_nonzero(retained) != 183:
        raise ValueError("Unexpected rank of the release covariance")
    whitened = u[:, retained].T / np.sqrt(s[retained, None])
    q, q_cov, chi2 = fit_whitened(whitened @ y, whitened @ design)

    projected = cholesky(basis.T @ cov @ basis, lower=True)
    b_y = solve_triangular(projected, basis.T @ y, lower=True)
    b_design = solve_triangular(projected, basis.T @ design, lower=True)
    q_proj, q_cov_proj, chi2_proj = fit_whitened(b_y, b_design)
    np.testing.assert_allclose(q, q_proj, rtol=0, atol=1e-11)
    np.testing.assert_allclose(q_cov, q_cov_proj, rtol=0, atol=1e-13)
    np.testing.assert_allclose(chi2, chi2_proj, rtol=0, atol=1e-10)
    if round(chi2, 4) != 117.5597:
        raise ValueError("Unexpected H0DN V00 minimum chi-square")
    axes = [eq["ihub"], eq["iabs"]]
    return q[axes], q_cov[np.ix_(axes, axes)], chi2


def midpoint(interval):
    return (Fraction(interval["lo"]) + Fraction(interval["hi"])) / 2


def verify(cache, plumb):
    mean, cov, chi2 = check_sources(cache, ROOT / "data")
    subprocess.run([plumb, "lock", "--check", "."], cwd=ROOT, check=True)
    result = subprocess.check_output([plumb, "--json", "check", "h0dn.plumb"], cwd=ROOT)
    report = json.loads(result)
    names = {"v00", "full_support", "reused_v00"}
    if report["expectations"] != dict.fromkeys(names, True):
        raise ValueError(f"Unmet native replay expectations: {report['expectations']}")
    findings = report["findings"]
    measured = findings["v00"]["measures"]
    diagnostics = {
        "projection.rank": "183",
        "projection.null_dim": "72",
        "projection.null_contrast_count": "65",
        "projection.null_contrast_max": "151/1000",
        "projection.null_design_sensitive": "false",
    }
    for name in ("v00", "full_support"):
        measures = findings[name]["measures"]
        if any(measures[key] != value for key, value in diagnostics.items()):
            raise ValueError(f"Unexpected {name} projection diagnostics: {measures}")

    factor = report["emitted"]["v00"]
    axis_labels = [axis["id"] for axis in factor["axes"]]
    if axis_labels != ["five_log10_h0", "M_B"] or factor["dof"] != 119:
        raise ValueError(f"Unexpected V00 axes or degrees of freedom: {axis_labels}, {factor['dof']}")
    std_axes = bin_axes("h0dn_v00_h0_mb")
    if any((native["role"], native["unit"]) != (std["role"], std["unit"])
           for native, std in zip(factor["axes"], std_axes, strict=True)):
        raise ValueError("V00 native and standard-library axes differ")
    printed_mean = table_values("h0dn_v00_h0_mb_means.json")
    printed_cov = matrix_values("h0dn_v00_h0_mb_cov.json")
    for interval, reference, printed in zip(factor["mean"], mean, printed_mean, strict=True):
        check_interval(interval, reference, 5e-8, rounding=2e-12)
        if abs(midpoint(interval) - printed) > Fraction("5e-11"):
            raise ValueError("V00 midpoint does not reproduce a printed standard-library mean")
    cov_error = 0
    for row, references, printed_row in zip(factor["cov_stat"], cov, printed_cov, strict=True):
        for interval, reference, printed in zip(row, references, printed_row, strict=True):
            check_interval(interval, reference, 1e-12, rounding=2e-15)
            cov_error = max(cov_error, abs(midpoint(interval) - printed))
    if cov_error > Fraction("5e-15"):
        raise ValueError("V00 midpoint does not reproduce the printed standard-library covariance")
    check_interval(factor["chi2_min"], chi2, 1e-8, rounding=1e-10)
    check_interval(factor["chi2_min"], Fraction("117.5597"), 1e-8, rounding=Fraction("0.00005"))

    five_log_h0, absolute_magnitude = map(midpoint, factor["mean"])
    h0 = 10 ** float(five_log_h0 / 5)
    h0_upper_sigma = h0 * (10 ** (float(midpoint(factor["cov_stat"][0][0]))**0.5 / 5) - 1)
    native_cov = [[float(midpoint(cell)) for cell in row] for row in factor["cov_stat"]]
    print(f"V00 native midpoint: 5 log10 H0 = {float(five_log_h0):.12f}, "
          f"H0 = {h0:.12f} (+{h0_upper_sigma:.12f}) km/s/Mpc, "
          f"M_B = {float(absolute_magnitude):.12f} mag")
    print(f"chi² = {float(midpoint(factor['chi2_min'])):.12f}, dof = {factor['dof']}")
    print(f"Covariance (mag²): {native_cov}")
    print(f"Max midpoint covariance difference vs std: {float(cov_error):.6g} mag²")
    print(f"References: 5 log10 H0 = {mean[0]:.12f}, M_B = {mean[1]:.12f} mag, chi² = {chi2:.12f}")
    print("72 discarded directions, 65 nonzero M101 rectangle contrasts, max 0.151 mag")
    print(f"Native pivot basis: {measured['projection.null_contrast_count']} nonzero contrasts")
    print("Full-support fit and overlapping pin both refused as expected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("--plumb", default="plumb")
    args = parser.parse_args()
    verify(args.cache, args.plumb)
