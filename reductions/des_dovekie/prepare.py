"""Stage the DES-Dovekie split-bin likelihood with its released precision."""

import argparse
import hashlib
import json
import sys
from decimal import Decimal
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from sn_staging import (axis, bin_axes, bin_redshifts, check_bin_redshifts,
                        design_for, reference_modulus, verify_sources, write_image)


ROOT = Path(__file__).resolve().parent
PINS = {
    "DES-Dovekie_HD.csv": "2f57019d783eaa976df80a41b0054171a2d994ee9808d715ce850c2df5720aaf",
    "STAT+SYS.npz": "ffd3124b32148b1372bd95fda9299269f0352a9f8eee02d416c610e38495463b",
}
LEGACY_EDGES = [0.0, 0.030, 0.035, 0.042, 0.052, 0.065, 0.10]
DES_EDGES = [0.07, 0.15, 0.21, 0.26, 0.31, 0.36, 0.41, 0.46, 0.51,
             0.56, 0.61, 0.66, 0.72, 0.78, 0.85, 0.94, 1.20]


def load(cache):
    verify_sources(cache, PINS)
    lines = [line.split() for line in (cache / "DES-Dovekie_HD.csv").read_text().splitlines()]
    header, = [line[1:] for line in lines if line and line[0] == "VARNAMES:"]
    rows = [dict(zip(header, line[1:], strict=True)) for line in lines if line and line[0] == "SN:"]
    n = len(rows)
    with np.load(cache / "STAT+SYS.npz") as data:
        upper = data["cov"]
        if n != 1820 or data["nsn"].tolist() != [n] or upper.dtype != np.float32 or upper.shape != (n * (n + 1) // 2,):
            raise ValueError("Unexpected Dovekie observation or precision shape")
        i, j = np.triu_indices(n)
        precision = np.empty((n, n), dtype=np.float64)
        precision[i, j] = precision[j, i] = upper
    return rows, precision


def stage(dest, precision, design, response):
    labels = [f"dovekie_{i:04d}" for i in range(len(response))]
    axis_path = dest / "rows.json"
    axis(axis_path, labels, ["dovekie_replay.equation"] * len(labels))
    with (dest / "design.csv").open("w") as stream:
        for col in design.T:
            stream.write(",".join(map(str, col)) + "\n")
    table = dict(schema_version="plumb.table/v1", id="distance_moduli",
                 axis_manifest_sha256=hashlib.sha256(axis_path.read_bytes()).hexdigest(),
                 columns=["value"], rows=[dict(label=label, values={"value": f"{Decimal.from_float(float(value)):f}"})
                                          for label, value in zip(labels, response, strict=True)])
    (dest / "response.json").write_text(json.dumps(table, separators=(",", ":")) + "\n")
    write_image(dest, "precision", precision)


def observations(cache):
    rows, precision = load(cache)
    items = bin_axes("dovekie_split")
    z = np.array([float(row["zHD"]) for row in rows])
    z_hel = np.array([float(row["zHEL"]) for row in rows])
    mu = np.array([float(row["MU"]) for row in rows])
    legacy = np.array([int(row["IDSURVEY"]) != 10 for row in rows])
    if legacy.sum() != 197:
        raise ValueError("Unexpected Dovekie legacy survey count")
    design = np.zeros((len(rows), 22), dtype=int)
    design[legacy, :6] = design_for(z[legacy], LEGACY_EDGES, items[:6])
    design[~legacy, 6:] = design_for(z[~legacy], DES_EDGES, items[6:])
    bin_z = bin_redshifts(z, design, np.diag(precision))
    check_bin_redshifts(items, bin_z)
    baseline = reference_modulus(z, z_hel) - design @ reference_modulus(bin_z, bin_z)
    return items, precision, design, mu - baseline - 40


def prepare(cache):
    items, precision, design, response = observations(cache)
    dest = ROOT / "data"
    dest.mkdir(exist_ok=True)
    axis(dest / "bins.json", (item["id"] for item in items), (item["role"] for item in items))
    stage(dest, precision, design, response)
    print("DES-Dovekie bin counts", design.sum(axis=0).tolist())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    prepare(parser.parse_args().cache)
