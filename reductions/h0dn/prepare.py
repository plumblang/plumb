"""Stage the pinned H0DN V00 network without solving it."""

import argparse
import configparser
import csv
import hashlib
import json
import re
import sys
import tempfile
from pathlib import Path
from unittest.mock import patch

import numpy as np


ROOT = Path(__file__).resolve().parent
COMMIT = "cc0a4b9f36e65470d514f254a3c5cffa463fbd94"
PINS = {
    "data/anchors.dat": "de5f22badce85b772343cc2f0f260790a06480753075a7c6dc3ecb4dbc9b52e7",
    "data/host_data.dat": "256ae37259e7bc000c4909811787d0e44816eb947e96eb0d3fb3ffbc767dffad",
    "data/sn1a_covar_pp.dat": "db2b84f18bf8319b0c6d7da46d574e58dce08de913e38e911ea6e0f8aa8a8aa6",
    "data/sn1a_calib.dat": "653317c0763677bbc96cb15eed355e13c65e94078da93d317ddab86e9a399768",
    "data/sn1a_hf_pp.dat": "6b3dd6591cfaade2a6bf4bdb632fafc504f1449b9c07db4176a14e8e2366258f",
    "data/sbf_calib.dat": "b4bf14c425b77fec9e161008518a2e78bf278fff8cc311f81ed458c0d8e40f8a",
    "data/sbf_hf.dat": "1e8e592f9dc66f74fefb77af6cd7df54afa2d8a778aef2f4a9f2edb08478d884",
    "data/megamaser.dat": "295ec37e82a7ed850ead33a8d920ea40c5ba02d109071b4c2becc11c04108223",
    "data/groups.dat": "b7909d0ed47f2e5bec0e612f37ecd389284a2d1b7c41014eaa4d1147cb34aba8",
    "h0_constrainer/configs/config.ini": "c8746e9777a345fbc4e73f996d9b611c557f12623a9d2aafd7456bb3676c3c0b",
}
CODE_PINS = {
    "__init__.py": "9cee7eb2d52fe01107fdcfb63a0f642c67936c30990430a99fff52adaf388401",
    "cli.py": "fbf39a645d73785cf3bc4fbdd105270d6efa6f5a5c3e7de0c2dd988ef256f593",
    "config_reader.py": "d7f43b4bb7e6eddb5f92b7d81619b6d532d477f00a5a220d6642710956955678",
    "data_loader.py": "0fe032b09dcba71bd6f602dabd7e3873a369fc09f8cf340b01584b9b31bf7c04",
    "equations.py": "1b4f8f81cd6f75cc241156ae1dbb80199cf4e58ab5752a0d5e4d2e9dff367236",
    "intercept.py": "fa98f8364cf7571498d4f3338c705e06696a8f25fd859a7b0dc61bf81c14d97c",
    "logger.py": "a2825d95ad9d3a8c0a2280ea946862e1a6e8572c6646ad8934c34c3604feea5f",
    "main.py": "1bf0ca486536fb29aed6f2e99c36ca898188481caa82bd198902578de7e3c397",
    "solver.py": "d44ac2d7d2f8b0ec8d2b33ebdc7102397010efe7135bc3ec30ba014d8ccf0136",
}
# Inputs to the release network, upstream compute_alpha outputs (mean, sigma,
# flow-only chi-square, flow-only dof). verify.py recomputes both intercepts.
FLOW_INPUTS = {
    "covar": (0.7163834210954624, 0.0018926416391806477, 206.76063643732303, 276),
    "mag_err": (-3.1280058634590975, 0.0031037757826860475, 94.74128003758474, 60),
}


class NetworkReady(Exception):
    """Stop the upstream program with its assembled equations."""


def capture(equations):
    raise NetworkReady(equations)


def load_network(cache, *, check_flow=False):
    release = (cache / f"H0DN-{COMMIT}").resolve()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        inputs = PINS | {f"h0_constrainer/h0_constrainer/{p}": h for p, h in CODE_PINS.items()}
        for name, expected in inputs.items():
            payload = (release / name).read_bytes()
            if hashlib.sha256(payload).hexdigest() != expected:
                raise ValueError(f"H0DN release hash mismatch: {release / name}")
            path = root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(payload)

        config = configparser.ConfigParser(interpolation=None)
        config.read(root / "h0_constrainer/configs/config.ini")
        config["DEFAULT"].update(datadir=str(root / "data"), warn="False", verbose="False")
        config_path = root / "v00.ini"
        with config_path.open("w") as stream:
            config.write(stream)

        sys.path.insert(0, str(root / "h0_constrainer"))
        try:
            from h0_constrainer import equations, main, solver

            upstream_intercept = equations.compute_alpha
            used = set()

            def intercept(*args, **kwargs):
                kind, = FLOW_INPUTS.keys() & kwargs.keys()
                if kind in used:
                    raise ValueError(f"Duplicate H0DN flow input: {kind}")
                used.add(kind)
                if check_flow:
                    actual = upstream_intercept(*args, **kwargs)
                    np.testing.assert_allclose(actual, FLOW_INPUTS[kind], rtol=2e-13, atol=0)
                return FLOW_INPUTS[kind]

            with patch.object(solver, "solve_system", capture), patch.object(
                equations, "compute_alpha", intercept
            ):
                try:
                    main.main(str(config_path))
                except NetworkReady as result:
                    if used != FLOW_INPUTS.keys():
                        raise ValueError("Unexpected H0DN flow inputs")
                    return result.args[0]
        finally:
            sys.path.pop(0)
    raise ValueError("H0DN V00 did not assemble an equation system")


def range_basis(descriptions):
    rows = {}
    for i, description in enumerate(descriptions[:111]):
        match = re.fullmatch(
            r"Host equation for (\w+) with MAS: ceph_hst&(N4258|LMC|MW)&R22", description
        )
        if match is None:
            raise ValueError(f"Unexpected H0DN rectangle row: {description}")
        host, anchor = match.groups()
        rows.setdefault(host, {})[anchor] = i
    anchors = ("N4258", "LMC", "MW")
    if len(rows) != 37 or any(set(block) != set(anchors) for block in rows.values()):
        raise ValueError("Expected 37 H0DN hosts with three anchors")

    basis = np.zeros((255, 183), dtype=np.int64)
    basis[111:, 39:] = np.eye(144, dtype=int)
    rectangles = []
    for j, host in enumerate(rows):
        block = rows[host]
        basis[list(block.values()), 2 + j] = 1
        for k, anchor in enumerate(anchors[1:]):
            basis[block[anchor], k] = 1
            if host != "M101":
                rectangles.append((block["N4258"], block[anchor],
                                   rows["M101"]["N4258"], rows["M101"][anchor]))
    labels = ["anchor_LMC", "anchor_MW", *(f"host_{host}" for host in rows),
              *(f"eq_{i:03}" for i in range(111, 255))]
    return basis, labels, rectangles


def write_json(path, document):
    content = (json.dumps(document, separators=(",", ":")) + "\n").encode()
    path.write_bytes(content)
    return hashlib.sha256(content).hexdigest()


def write_axes(path, labels, roles):
    return write_json(path, dict(
        schema_version="plumb.axis_manifest/v1", id=path.stem,
        items=[dict(id=label, role=role, unit="mag", coordinate="")
               for label, role in zip(labels, roles, strict=True)],
    ))


def numeric(value):
    return str(int(value)) if value == int(value) else repr(float(value))


def write_csv(path, matrix):
    with path.open("w", newline="") as stream:
        csv.writer(stream, lineterminator="\n").writerows(
            [numeric(value) for value in row] for row in matrix
        )


def prepare(cache):
    eq = load_network(cache)
    basis, retained, _ = range_basis(eq["eq_descr"])
    y, design, cov = eq["yval"], eq["coeffs"].copy(), eq["covar"]
    if (y.shape, design.shape, cov.shape) != ((255,), (255, 64), (255, 255)):
        raise ValueError("Unexpected H0DN V00 dimensions")
    np.testing.assert_array_equal(cov, cov.T)
    design[:, eq["ihub"]] /= 5

    dest = ROOT / "data"
    dest.mkdir(exist_ok=True)
    labels = [f"eq_{i:03}" for i in range(255)]
    rows_sha = write_axes(dest / "rows.json", labels, ["h0dn_replay.equation"] * 255)
    params = [f"coefficient_{i:02}" for i in range(64)]
    roles = ["h0dn_replay.equation"] * 64
    params[eq["ihub"]], roles[eq["ihub"]] = "five_log10_h0", "h0dn.five_log10_h0"
    params[eq["iabs"]], roles[eq["iabs"]] = "M_B", "sn.m_b_pantheon_plus"
    write_axes(dest / "parameters.json", params, roles)
    write_axes(dest / "retained.json", retained, ["h0dn_replay.equation"] * 183)
    write_json(dest / "response.json", dict(
        schema_version="plumb.table/v1", id="response", axis_manifest_sha256=rows_sha,
        columns=["value"], rows=[dict(label=label, values={"value": numeric(value)})
                                 for label, value in zip(labels, y, strict=True)],
    ))
    write_csv(dest / "design.csv", design.T)
    write_csv(dest / "covariance.csv", cov)
    write_csv(dest / "basis.csv", basis)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    prepare(parser.parse_args().cache)
