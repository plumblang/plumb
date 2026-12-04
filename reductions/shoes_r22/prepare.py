"""Prepare source-ordered Plumb inputs from the three pinned SH0ES FITS images.

Pass the directory populated by hubble-tension/scripts/fetch_upstream.py.
Only integer row/column selections and axis labels are generated here.
"""

import argparse
import hashlib
import json
import shutil
from pathlib import Path

import numpy as np
from astropy.io import fits


DEST = Path(__file__).resolve().parent / "data"
PINS = {
    "y": "10bb034ca3fff53f6625c9fe47ebd054b37ef45d1140af1c766831cfa6871433",
    "l": "9a2ce872dd20ed4fdf5005ce62a805d3eefbbb0b20b0c614013e7c0094009db8",
    "c": "a42778672d25df7a559bd2949b1e412b99b2e35dd9a36895f6b38828be019172",
}
PARAMS = [f"host_mu_{i:02}" for i in range(37)] + [
    "delta_mu_N4258", "M_H", "delta_mu_LMC", "mu_M31", "delta_b_W",
    "M_B", "Z_W", "X", "delta_zp", "five_log_H0",
]


def axis(name, items):
    rows = [dict(id=label, role=role, unit="mag", coordinate="") for label, role in items]
    doc = dict(schema_version="plumb.axis_manifest/v1", id=name, items=rows)
    (DEST / (name + ".json")).write_text(json.dumps(doc, separators=(",", ":")) + "\n")


def write_rows(tag, ids):
    axis(tag + "_rows", [(f"r22_{i:04}", "r22.equation") for i in ids])


def write_params(tag, ids):
    roles = {"M_H": "r22.cepheid_zero", "M_B": "sn.m_b_pantheon_plus",
             "five_log_H0": "r22.log_rate"}
    axis(tag + "_params", [(PARAMS[i], roles.get(PARAMS[i], "r22.coefficient")) for i in ids])


def prepare(directory):
    DEST.mkdir(exist_ok=True)
    images = []
    for letter, expected in PINS.items():
        path = directory / f"all{letter}_shoes_ceph_topantheonwt6.0_112221.fits"
        with path.open("rb") as stream:
            if hashlib.file_digest(stream, "sha256").hexdigest() != expected:
                raise ValueError(f"SH0ES release hash mismatch for {path}")
        dest = DEST / ("full_" + letter + ".fits")
        shutil.copyfile(path, dest)
        images.append(fits.getdata(dest))
    y, design, cov = images
    if (y.shape, design.shape, cov.shape) != ((3492,), (47, 3492), (3492, 3492)):
        raise ValueError("Unexpected SH0ES release dimensions")
    np.testing.assert_array_equal(cov, cov.T)

    rows, params = np.arange(3492), np.arange(47)
    write_rows("full", rows)
    write_params("full", params)
    mw = np.array([3207, 3208])
    rest = np.setdiff1d(rows, mw)
    np.testing.assert_array_equal(cov[np.ix_(mw, rest)], 0)
    np.testing.assert_array_equal(np.flatnonzero(np.any(design[:, mw], axis=1)), [38])
    np.testing.assert_array_equal(design[38, mw], 1)
    # M_B enters the 77 calibrator light curves and 277 flow equations.
    np.testing.assert_array_equal(np.flatnonzero(design[42]), np.r_[3130:3207, 3215:3492])
    np.testing.assert_array_equal(design[42, design[42] != 0], 1)
    # Only Hubble-flow rows carry the final -5 log H0 coefficient.
    np.testing.assert_array_equal(design[46, :3215], 0)
    np.testing.assert_array_equal(design[46, 3215:], -1)
    for tag, selected, columns in (
        ("mw", mw, [38]), ("rest", rest, params), ("cal", rows[:3215], params[:46]),
        ("cal_rest", rest[rest < 3215], params[:46]),
    ):
        write_rows(tag, selected)
        if tag in {"mw", "cal"}:
            write_params(tag, columns)
        for k, values in (("y", y[selected]), ("l", design[np.ix_(columns, selected)]),
                          ("c", cov[np.ix_(selected, selected)])):
            fits.writeto(DEST / f"{tag}_{k}.fits", values, overwrite=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    prepare(parser.parse_args().directory)
