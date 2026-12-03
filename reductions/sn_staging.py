"""Shared numeric staging for the Pantheon+ and DES-Dovekie reductions."""

import hashlib
import json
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
    return (design.T @ (z * weight)) / (design.T @ weight)


def check_bin_redshifts(axes, z):
    for item, value in zip(axes, z, strict=True):
        if item["coordinate"] != f"z={value:.8f}":
            raise ValueError(f"Representative redshift disagrees with std: {item['id']}")


def reference_modulus(z_hd, z_hel):
    # Fixed 24-node flat LCDM reference of the published compressions.
    nodes, weights = np.polynomial.legendre.leggauss(24)
    u = z_hd[:, None] * (0.5 * (nodes + 1))
    chi = z_hd * np.sum((0.5 * weights) / np.sqrt(0.3 * (1 + u)**3 + 0.7), axis=1)
    return 5 * np.log10((299792.458 / 70) * (1 + z_hel) * chi) + 25


def write_image(dest, name, values):
    fits.writeto(dest / f"{name}.fits", np.asarray(values, dtype=np.float64), overwrite=True)
