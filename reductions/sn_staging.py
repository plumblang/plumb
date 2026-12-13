"""Shared numeric staging for the Pantheon+ and DES-Dovekie reductions."""

import hashlib
import json
from math import fsum
from pathlib import Path

import numpy as np
from astropy.io import fits


STD_DATA = Path(__file__).resolve().parents[1] / "std" / "data"


def verify_sources(cache, pins):
    for name, pin in pins.items():
        with (cache / name).open("rb") as stream:
            if hashlib.file_digest(stream, "sha256").hexdigest() != pin:
                raise ValueError(f"Release hash mismatch: {cache / name}")


def axis(path, labels, roles):
    items = [dict(id=label, role=role, unit="mag", coordinate="")
             for label, role in zip(labels, roles, strict=True)]
    write_axis(path, items)


def write_axis(path, items):
    doc = dict(schema_version="plumb.axis_manifest/v1", id=path.stem, items=items)
    path.write_text(json.dumps(doc, separators=(",", ":")) + "\n")


def bin_axes(name):
    return json.loads((STD_DATA / f"{name}_axes.json").read_text())["items"]


def design_for(z, edges, labels):
    bins = np.searchsorted(edges, z, side="right") - 1
    if np.any((bins < 0) | (bins >= len(labels))):
        raise ValueError("Redshift outside the published compression bins")
    design = np.eye(len(labels), dtype=int)[bins]
    if np.any(design.sum(axis=0) == 0):
        raise ValueError("Empty redshift bin")
    return design


def bin_redshifts(z, design, weight):
    if (design.ndim != 2 or z.shape != weight.shape or z.shape != (len(design),)
            or not np.all((design == 0) | (design == 1)) or not np.all(design.sum(axis=1) == 1)
            or not np.all(design.sum(axis=0) > 0) or not np.all(np.isfinite(z))
            or not np.all(np.isfinite(weight) & (weight > 0))):
        raise ValueError("Expected one redshift bin and a positive weight per observation")
    # Keep the byte-pinned response independent of BLAS summation order.
    weighted = z * weight
    return np.array([fsum(weighted[col]) / fsum(weight[col])
                     for col in design.T.astype(bool)])


def check_bin_redshifts(axes, z):
    for item, value in zip(axes, z, strict=True):
        if item["coordinate"] != f"z={value:.8f}":
            raise ValueError(f"Representative redshift disagrees with std: {item['id']}")


def reference_modulus(z_hd, z_hel):
    # Evaluate the same 24-node reference before a single binary64 rounding.
    # Vectorized logarithms otherwise give platform-dependent artifact hashes.
    from mpmath import mp

    with mp.workdps(45):
        x, weights = mp.gauss_quadrature(24, "legendre")
        nodes = [(u + 1) / 2 for u in x]
        distance = mp.mpf("299792.458") / 70

        def modulus(redshift, helio):
            z = mp.mpf(float(redshift))
            chi = z / 2 * mp.fsum(w / mp.sqrt((3 * (1 + z * u)**3 + 7) / 10)
                                  for u, w in zip(nodes, weights, strict=True))
            return float(5 * mp.log10(distance * (1 + mp.mpf(float(helio))) * chi) + 25)

        return np.array([modulus(z, h) for z, h in zip(z_hd, z_hel, strict=True)])


def write_image(dest, name, values):
    fits.writeto(dest / f"{name}.fits", np.asarray(values, dtype=np.float64), overwrite=True)
