"""Verify the native split and DES marginal against an independent precision solve."""

import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
from astropy.io import fits
from scipy.linalg import cholesky, svd

from prepare import ROOT, observations

sys.path.insert(0, str(ROOT.parent))
from sn_verify import (check_axes, check_emission, check_factor, check_rows, matrix_values,
                       native_check, table_values)


def verify(cache, plumb):
    artifacts = ROOT / "data"
    items, precision, raw_design, response = observations(cache)
    check_axes(artifacts / "bins.json", items)
    check_rows(artifacts / "rows.json", (f"dovekie_{i:04d}" for i in range(len(response))),
               "dovekie_replay.equation")
    factors = native_check(plumb, ROOT, "dovekie", {"survey_split", "duplicate_des"})
    np.testing.assert_array_equal(fits.getdata(artifacts / "precision.fits"), precision)
    staged_design = np.loadtxt(artifacts / "design.csv", delimiter=",", dtype=int)
    np.testing.assert_array_equal(staged_design, raw_design.T)
    staged = json.loads((artifacts / "response.json").read_text())["rows"]
    if [Fraction(row["values"]["value"]) for row in staged] != [Fraction(v) for v in response]:
        raise ValueError("Staged response differs from the bin-adjusted moduli")
    whitening = cholesky(precision)
    y = whitening @ response
    design = whitening @ raw_design
    u, singular, vh = svd(design, full_matrices=False)
    inverse = vh.T / singular
    params = inverse @ (u.T @ y)
    cov = inverse @ inverse.T
    residual = y - design @ params
    loss = float(residual @ residual)
    dof = len(y) - len(params)

    published_mean = table_values("dovekie_split_means.json")
    published_cov = matrix_values("dovekie_split_cov.csv")
    for name, selected in (("survey_split", slice(None)), ("survey_split.des_only", slice(6, None))):
        check_emission(factors[name], items[selected])
        check_factor(factors[name], params[selected], cov[selected, selected], loss, dof,
                     widths=(1e-5, 1e-7, 1e-3), published_mean=published_mean[selected],
                     published_cov=[row[selected] for row in published_cov[selected]])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    parser.add_argument("--plumb", default="plumb")
    args = parser.parse_args()
    verify(args.cache, args.plumb)
