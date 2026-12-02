#!/usr/bin/env python3
"""Pair the pinned FIELDS electron-density and SWEAP proton records.

Use cdflib 1.3.8 and the same SWEAP source files as extract_solar_wind.py.
Run with the directory holding the three CDFs and the standard-library data directory.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path

import numpy as np

from extract_solar_wind import PRODUCTS, WINDOWS, read_cdf, release_bounds, tt2000


QTN_PATH = "fields/l3/rfs_lfr_qtn/psp_fld_l3_rfs_lfr_qtn_20181101_20181114_v01.cdf"
QTN_SHA256 = "096690820b0d3c5993e6a8d1b44a229e6561ae319eb40598104c4d42a87336c9"
ARTIFACT_ID = "psp_qtn_density"
COLUMNS = (
    "day", "region", "qtn_time_s", "spc_time_s", "electron_density",
    "frequency_bin_lower_density", "frequency_bin_upper_density", "proton_density",
)


def seconds_since_midnight(epoch, midnight):
    seconds, nanoseconds = divmod(int(epoch) - int(midnight), 10**9)
    return f"{seconds}.{nanoseconds:09d}"


def paired_rows(source):
    qtn = read_cdf(source, QTN_PATH, QTN_SHA256)
    qtn_times = qtn.varget("Epoch")
    density_names = ("N_elec", "N_elec_deltalow", "N_elec_deltahigh")
    electron, lower, upper = [qtn.varget(name) for name in density_names]
    good_qtn = qtn.varget("N_elec_dqf") == 5
    for name, values in zip(density_names, (electron, lower, upper), strict=True):
        if qtn.varattsget(name)["UNITS"] != "cm^{-3}":
            raise ValueError(f"Unexpected FIELDS units for {name}")
        good_qtn &= release_bounds(qtn, name, values)
    if not np.all((lower[good_qtn] < electron[good_qtn]) & (electron[good_qtn] < upper[good_qtn])):
        raise ValueError("QTN density bounds do not bracket their reported centres")

    for day, windows in WINDOWS.items():
        spc = read_cdf(source, f"sweap/spc/l3/l3i/2018/psp_swp_spc_l3i_201811{day:02d}_v01.cdf", PRODUCTS[day][2])
        spc_times = spc.varget("Epoch")
        proton = spc.varget("np_moment")
        if spc.varattsget("np_moment")["UNITS"] != "cm^{-3}":
            raise ValueError("Unexpected SWEAP proton density units")
        good_spc = (spc.varget("general_flag") == 0) & release_bounds(spc, "np_moment", proton)
        if np.any(np.diff(qtn_times) <= 0) or np.any(np.diff(spc_times) <= 0):
            raise ValueError("Source times must be strictly increasing")
        midnight = tt2000(day, "00:00:00")
        for region, (begin, end) in enumerate(windows):
            start, stop = tt2000(day, begin), tt2000(day, end)
            qtn_indices = np.flatnonzero(good_qtn & (start <= qtn_times) & (qtn_times < stop))
            spc_indices = np.flatnonzero(good_spc & (start <= spc_times) & (spc_times < stop))
            if not len(qtn_indices) or not len(spc_indices):
                raise ValueError(f"No qualified records for {day=} {region=}")
            region_name = ("before", "interior", "after")[region]
            used_spc_indices = set()
            for number, i in enumerate(qtn_indices, start=1):
                j = spc_indices[np.argmin(np.abs(spc_times[spc_indices] - qtn_times[i]))]
                if abs(int(qtn_times[i]) - int(spc_times[j])) > 1_000_000_000 or j in used_spc_indices:
                    raise ValueError(f"No distinct SWEAP match within 1 s for QTN record {i}")
                used_spc_indices.add(j)
                values = (
                    str(day), str(region), seconds_since_midnight(qtn_times[i], midnight),
                    seconds_since_midnight(spc_times[j], midnight),
                    *(f"{float(value):.9f}" for value in (electron[i], lower[i], upper[i], proton[j])),
                )
                label = f"nov{day:02d}_{region_name}_{number:02d}"
                yield {"label": label, "values": dict(zip(COLUMNS, values, strict=True))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cdf_directory", type=Path)
    parser.add_argument("out_directory", type=Path)
    args = parser.parse_args()
    rows = list(paired_rows(args.cdf_directory))
    axes = {
        "schema_version": "plumb.axis_manifest/v1", "id": ARTIFACT_ID,
        "items": [
            {"id": row["label"], "role": "psp_qtn.electron_number_density", "unit": "cm^-3",
             "coordinate": f"record={i}"}
            for i, row in enumerate(rows, start=1)
        ],
    }
    axis_bytes = (json.dumps(axes, indent=2) + "\n").encode()
    table = {
        "schema_version": "plumb.table/v1", "id": ARTIFACT_ID,
        "axis_manifest_sha256": sha256(axis_bytes).hexdigest(), "columns": list(COLUMNS), "rows": rows,
    }
    (args.out_directory / f"{ARTIFACT_ID}.axes.json").write_bytes(axis_bytes)
    (args.out_directory / f"{ARTIFACT_ID}.table.json").write_bytes((json.dumps(table, indent=2) + "\n").encode("utf-8"))


if __name__ == "__main__":
    main()
