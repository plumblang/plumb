"""Verify the native Pantheon+ fits and independently check the projected cross row."""

import argparse
import sys
from decimal import Decimal
from pathlib import Path

import numpy as np
from astropy.io import fits
from scipy.linalg import cholesky, solve_triangular, svd

from prepare import ROOT, load, shape_data

sys.path.insert(0, str(ROOT.parent))
from sn_staging import bin_axes
from sn_verify import (check_axes, check_emission, check_factor, check_rows, matrix_values,
                       native_check, table_values)


def projector(cov, design):
    lower = cholesky(cov, lower=True)
    white_design = solve_triangular(lower, design, lower=True)
    u, singular, vh = svd(white_design, full_matrices=False)
    white_weights = (vh.T / singular) @ u.T
    return lower, white_design, white_weights


def verify(cache, plumb):
    nominal, hoyt, cov, cal, retain = load(cache)
    artifacts = ROOT / "data"
    items, shape, baseline = shape_data(nominal, cov, retain)
    axes = {"cal": bin_axes("pantheon_calibrator"), "shape": items}
    check_axes(artifacts / "joint_bins.json", axes["cal"] + axes["shape"])
    for tag, mask in (("cal", cal), ("shape", retain)):
        check_axes(artifacts / f"{tag}_bins.json", axes[tag])
        check_rows(artifacts / f"{tag}_rows.json", (f"pp_{i:04d}" for i in np.flatnonzero(mask)),
                   "pp_replay.equation")
    np.testing.assert_array_equal(fits.getdata(artifacts / "cal_design.fits"), np.ones((1, cal.sum())))
    np.testing.assert_array_equal(fits.getdata(artifacts / "shape_design.fits"), shape.T)
    np.testing.assert_array_equal(fits.getdata(artifacts / "joint_design.fits"),
                                  np.vstack([np.zeros(retain.sum()), shape.T]))
    response = [float(Decimal(nominal[i]["m_b_corr"]) - Decimal(nominal[i]["CEPH_DIST"]) + 19)
                for i in np.flatnonzero(cal)]
    np.testing.assert_array_equal(fits.getdata(artifacts / "cal.fits"), response)
    for tag, table in (("nominal", nominal), ("hoyt", hoyt)):
        apparent = np.array([float(table[i]["m_b_corr"]) for i in np.flatnonzero(retain)])
        np.testing.assert_array_equal(fits.getdata(artifacts / f"{tag}.fits"), apparent - baseline)
    factors = native_check(plumb, ROOT, "pantheon",
                           {"calibrator", "nominal", "hoyt", "refused_independent_calibrator"})

    estimators = {}
    for tag, design_name, mask, offset, mean_path, column, cov_path in (
        ("calibrator", "cal", cal, -19, "pantheon_calibrator_mean.json", "value",
         "pantheon_calibrator_cov.csv"),
        ("nominal", "shape", retain, 0, "pantheon_disjoint_means.json", "value",
         "pantheon_disjoint_cov.csv"),
        ("hoyt", "shape", retain, 0, "pantheon_disjoint_means.json", "hoyt_value",
         "pantheon_disjoint_cov.csv"),
    ):
        check_emission(factors[tag], axes[design_name])
        design = fits.getdata(artifacts / f"{design_name}_design.fits").T
        np.testing.assert_array_equal(fits.getdata(artifacts / f"{design_name}_cov.fits"),
                                      cov[np.ix_(mask, mask)])
        y = fits.getdata(artifacts / f"{'cal' if tag == 'calibrator' else tag}.fits")
        lower, white_design, white_weights = projector(cov[np.ix_(mask, mask)], design)
        white_y = solve_triangular(lower, y, lower=True)
        params = white_weights @ white_y
        residual = white_y - white_design @ params
        estimators[tag] = (lower, white_weights)
        check_factor(factors[tag], params + offset, white_weights @ white_weights.T,
                     float(residual @ residual), len(y) - len(params),
                     widths=(1e-5, 1e-7, 1e-3),
                     published_mean=table_values(mean_path, column),
                     published_cov=matrix_values(cov_path))

    cal_lower, cal_weights = estimators["calibrator"]
    cross = cov[np.ix_(cal, retain)]
    published = np.asarray(matrix_values("pantheon_calibrator_shape_cross.csv"), dtype=float)
    for tag in ("nominal", "hoyt"):
        shape_lower, shape_weights = estimators[tag]
        cross_white_cal = solve_triangular(cal_lower, cross, lower=True)
        cross_white = solve_triangular(shape_lower, cross_white_cal.T, lower=True).T
        projected = cal_weights @ cross_white @ shape_weights.T
        np.testing.assert_allclose(projected, published, atol=2e-15, rtol=6e-11)
        print(tag, "calibrator/shape cross-covariance (mag²)", projected.tolist()[0])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("--plumb", default="plumb")
    args = parser.parse_args()
    verify(args.cache, args.plumb)
