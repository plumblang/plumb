"""Stage the pinned Pantheon+ releases without solving the fits."""

import argparse
import sys
from decimal import Decimal
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from sn_staging import (axis, bin_axes, bin_redshifts, check_bin_redshifts,
                        design_for, reference_modulus, verify_sources, write_axis, write_image)


ROOT = Path(__file__).resolve().parent
PINS = {
    "Pantheon+SH0ES.dat": "1cb0fc379ef066afdc2ffd1857681cc478024570d8a3eba284fb645775198cf8",
    "Pantheon+SH0ES_STAT+SYS.cov": "abf806d966485e64afdb359c87bffc0ecc00d05eff0a31ced66f247385df0fdc",
    "Pantheon+SH0ES_HoytFixLowZbiasCorr.dat": "9df8095e11d33541b95aebce2dfce9ddd95da970b7ed8bc403835cfce517128b",
}
EDGES = [0.010, 0.018, 0.025, 0.033, 0.045, 0.065, 0.100, 0.145, 0.195, 0.250,
         0.310, 0.375, 0.445, 0.520, 0.600, 0.700, 0.820, 0.980, 1.250, 1.600, 2.350]


def rows(path):
    lines = [line.split() for line in path.read_text().splitlines() if line.strip()]
    return [dict(zip(lines[0], line, strict=True)) for line in lines[1:]]


def selection(table, *, nominal=False):
    flagged = {row["CID"] for row in table
               if row["IS_CALIBRATOR"] == "1" or row["USED_IN_SH0ES_HF"] == "1"}
    if nominal and len(flagged) != 281:
        raise ValueError("Unexpected flagged Pantheon+ CID count")
    return np.array([row["CID"] not in flagged and Decimal(row["zHD"]) > Decimal("0.01")
                     for row in table])


def load(cache):
    verify_sources(cache, PINS)
    nominal, hoyt = (rows(cache / name) for name in
                     ("Pantheon+SH0ES.dat", "Pantheon+SH0ES_HoytFixLowZbiasCorr.dat"))
    retain = selection(nominal, nominal=True)
    cal = np.array([row["IS_CALIBRATOR"] == "1" for row in nominal])
    if (len(nominal), cal.sum(), retain.sum()) != (1701, 77, 1298) or np.any(cal & retain):
        raise ValueError("Unexpected Pantheon+ row counts")
    if not np.array_equal(retain, selection(hoyt)):
        raise ValueError("Hoyt selection differs from the nominal selection")
    if len({row["CID"] for row, keep in zip(nominal, retain, strict=True) if keep}) != 1228:
        raise ValueError("Unexpected retained Pantheon+ CID count")
    aliases = {"1994DRichmond": "1994D", "2005df_ANU": "2005df", "2008fv_comb": "2008fv"}
    shifted = []
    for i, (a, b) in enumerate(zip(nominal, hoyt, strict=True)):
        if a.keys() != b.keys() or aliases.get(a["CID"], a["CID"]) != b["CID"]:
            raise ValueError(f"Hoyt row {i} differs in identity")
        if any(Decimal(a[key]) != Decimal(b[key]) for key in a.keys() - {"CID", "m_b_corr"}):
            raise ValueError(f"Hoyt row {i} differs outside m_b_corr")
        shifted.append(Decimal(a["m_b_corr"]) != Decimal(b["m_b_corr"]))
    shifted = np.array(shifted)
    if shifted[cal].any() or (shifted.sum(), shifted[retain].sum()) != (114, 61):
        raise ValueError("Unexpected Hoyt magnitude changes")
    raw = np.fromfile(cache / "Pantheon+SH0ES_STAT+SYS.cov", sep=" ")
    if raw[0] != 1701 or raw.size != 1 + 1701**2:
        raise ValueError("Unexpected Pantheon+ covariance shape")
    cov = raw[1:].reshape(1701, 1701)
    print("Pantheon+ maximum transpose asymmetry (mag^2)", np.max(np.abs(cov - cov.T)))
    return nominal, hoyt, 0.5 * (cov + cov.T), cal, retain


def shape_data(nominal, cov, retain):
    items = bin_axes("pantheon_disjoint")
    z = np.array([float(row["zHD"]) for row in nominal])[retain]
    z_hel = np.array([float(row["zHEL"]) for row in nominal])[retain]
    design = design_for(z, EDGES, items)
    cov_shape = cov[np.ix_(retain, retain)]
    bin_z = bin_redshifts(z, design, 1 / np.diag(cov_shape))
    check_bin_redshifts(items, bin_z)
    baseline = reference_modulus(z, z_hel) - design @ reference_modulus(bin_z, bin_z)
    return items, design, baseline


def prepare(cache):
    nominal, hoyt, cov, cal, retain = load(cache)
    dest = ROOT / "data"
    dest.mkdir(exist_ok=True)
    items, design, baseline = shape_data(nominal, cov, retain)
    for name, table in (("nominal", nominal), ("hoyt", hoyt)):
        apparent = np.array([float(row["m_b_corr"]) for row in table])[retain]
        write_image(dest, name, apparent - baseline)
    calibrators = [row for row, keep in zip(nominal, cal, strict=True) if keep]
    response = [float(Decimal(row["m_b_corr"]) - Decimal(row["CEPH_DIST"]) + 19)
                for row in calibrators]
    for tag, mask, params, matrix, cov_block in (
        ("cal", cal, bin_axes("pantheon_calibrator"), np.ones((1, 77)), cov[np.ix_(cal, cal)]),
        ("shape", retain, items, design.T, cov[np.ix_(retain, retain)]),
    ):
        row_ids = [f"pp_{i:04d}" for i in np.flatnonzero(mask)]
        axis(dest / f"{tag}_rows.json", row_ids, ["pp_replay.equation"] * len(row_ids))
        write_axis(dest / f"{tag}_bins.json", params)
        write_image(dest, f"{tag}_design", matrix)
        write_image(dest, f"{tag}_cov", cov_block)
    joint_params = bin_axes("pantheon_calibrator") + items
    write_axis(dest / "joint_bins.json", joint_params)
    write_image(dest, "joint_design", np.vstack([np.zeros(len(baseline)), design.T]))
    write_image(dest, "cal", response)
    print("Pantheon+ shape bin counts", design.sum(axis=0).tolist())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    prepare(parser.parse_args().cache)
