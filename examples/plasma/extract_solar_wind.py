#!/usr/bin/env python3
"""Regenerate the two Parker Solar Probe numerical assets from NASA SPDF CDFs.

Install cdflib 1.3.8 and NumPy 2.5.5, then run from the repository root:
    python examples/plasma/extract_solar_wind.py /tmp/psp-cdf std/data
Place the four versioned CDF files named in event_rows in /tmp/psp-cdf first.
"""

import argparse
from hashlib import file_digest, sha256
import json
from pathlib import Path

from cdflib import CDF, cdfepoch
import numpy as np


ARCHIVE = "https://spdf.gsfc.nasa.gov/pub/data/psp/"
PRODUCTS = {
    4: ("0412", "594011757c021543bdb652fe1c0c07220c3ae52b84bc99cce7901fefd28501c6",
        "5a57b34a2b3f612052d6970ecb1405feb16ee2c734bbad535351048632a187d3"),
    6: ("0618", "15de81f55c295dd581a98123e4d4e59dfe12a4172034356d8091e6407b3b7cb3",
        "4fe5f1878dc57e4810b43809615344ea58a75c1d327a91b1e31b95912a78655c"),
}
WINDOWS = {
    4: (("17:04:30", "17:05:20"), ("17:05:40", "17:06:20"), ("17:07:00", "17:07:50")),
    6: (("23:29:10", "23:30:49"), ("23:33:51", "23:38:12"), ("23:40:20", "23:42:56")),
}
COLUMNS = (
    "day", "region", "start_s", "stop_s", "spc_records", "matched", "max_skew_s", "max_gap_s",
    "b_r", "b_t", "b_n", "mean_b_magnitude", "mean_b_squared", "v_r", "v_t", "v_n", "proton_density",
)


def read_cdf(source, relative_path, digest):
    path = source / Path(relative_path).name
    if not path.is_file():
        raise ValueError(f"Download {ARCHIVE}{relative_path} to {path}")
    with path.open("rb") as file:
        if file_digest(file, "sha256").hexdigest() != digest:
            raise ValueError(f"Source digest differs for {path}")
    return CDF(path)


def release_bounds(cdf, variable, values):
    metadata = cdf.varattsget(variable)
    valid = (np.isfinite(values) & (values != metadata["FILLVAL"])
             & (values >= metadata["VALIDMIN"]) & (values <= metadata["VALIDMAX"]))
    return valid.all(axis=1) if values.ndim == 2 else valid


def tt2000(day, utc):
    return cdfepoch.parse(f"2018-11-{day:02d}T{utc}.000000000")


def event_rows(day, source):
    mag_file, mag_sha, spc_sha = PRODUCTS[day]
    mag = read_cdf(source, f"fields/l2/mag_rtn/2018/psp_fld_l2_mag_rtn_201811{mag_file}_v02.cdf", mag_sha)
    spc = read_cdf(source, f"sweap/spc/l3/l3i/2018/psp_swp_spc_l3i_201811{day:02d}_v01.cdf", spc_sha)
    if list(mag.varget("label_RTN")) != ["B_R", "B_T", "B_N"]:
        raise ValueError("Unexpected FIELDS component order")
    if [label.strip() for label in spc.varget("vp_moment_RTN_LABL_1")] != ["vp_moment_R", "vp_moment_T", "vp_moment_N"]:
        raise ValueError("Unexpected SPC component order")
    if [label.strip() for label in spc.varget("unit_velocity")] != ["km/s"] * 3:
        raise ValueError("Unexpected SPC velocity unit")
    if mag.varattsget("psp_fld_l2_mag_RTN")["UNITS"] != "nT":
        raise ValueError("Unexpected FIELDS flux density unit")
    if spc.varattsget("np_moment")["UNITS"] != "cm^{-3}":
        raise ValueError("Unexpected SPC number density unit")
    mag_epoch = mag.varget("epoch_mag_RTN")
    spc_epoch = spc.varget("Epoch")
    flag_epoch = mag.varget("epoch_quality_flags")
    for epoch in (mag_epoch, spc_epoch, flag_epoch):
        if np.any(np.diff(epoch) <= 0):
            raise ValueError("CDF TT2000 epochs must be strictly increasing")
    mag_quality = mag.varget("psp_fld_l2_quality_flags")
    spc_quality = spc.varget("general_flag")
    field = mag.varget("psp_fld_l2_mag_RTN")
    velocity = spc.varget("vp_moment_RTN")
    density = spc.varget("np_moment")
    spc_valid = ((spc_quality == 0) & release_bounds(spc, "vp_moment_RTN", velocity)
                 & release_bounds(spc, "np_moment", density))
    midnight = tt2000(day, "00:00:00")

    for region, (start, stop) in enumerate(WINDOWS[day]):
        lo, hi = tt2000(day, start), tt2000(day, stop)
        within = (lo <= spc_epoch) & (spc_epoch < hi)
        eligible = np.flatnonzero(within & spc_valid)
        epoch = spc_epoch[eligible]

        after = np.searchsorted(mag_epoch, epoch)
        if np.any((after == 0) | (after == len(mag_epoch))):
            raise ValueError("FIELDS coverage does not bracket SPC")
        before = after - 1
        nearest = np.where(epoch - mag_epoch[before] <= mag_epoch[after] - epoch, before, after)
        mag_times = mag_epoch[nearest]
        minute = np.searchsorted(flag_epoch, mag_times, side="right") - 1
        skew = abs(mag_times - epoch)
        vectors = field[nearest]
        valid = ((minute >= 0) & (mag_times - flag_epoch[minute] < 60_000_000_000)
                 & (mag_quality[minute] == 0) & (skew <= 2_000_000)
                 & release_bounds(mag, "psp_fld_l2_mag_RTN", vectors))
        kept = eligible[valid]
        if not len(kept):
            raise ValueError(f"No quality-qualified pairs for {day=} {region=}")

        b = vectors[valid].astype(np.float64)
        b_squared = np.sum(b**2, axis=1)
        b_mean = b.mean(axis=0)
        v_mean = velocity[kept].mean(axis=0, dtype=np.float64)
        n_mean = density[kept].mean(dtype=np.float64)
        gap = np.diff(np.concatenate(([lo], spc_epoch[kept], [hi]))).max()
        label = f"nov{day:02d}_{('before', 'interior', 'after')[region]}"
        values = [
            str(day), str(region), str((lo - midnight) // 1_000_000_000),
            str((hi - midnight) // 1_000_000_000), str(np.count_nonzero(within)), str(len(kept)),
            f"{skew[valid].max() / 1e9:.9f}", f"{gap / 1e9:.9f}",
            *(f"{component * 1e-9:.12e}" for component in b_mean),
            f"{np.sqrt(b_squared).mean() * 1e-9:.12e}", f"{b_squared.mean() * 1e-18:.12e}",
            *(f"{component:.9f}" for component in v_mean), f"{n_mean:.9f}",
        ]
        yield {"label": label, "values": dict(zip(COLUMNS, values, strict=True))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    label = "psp_solar_wind"
    rows = [row for day in WINDOWS for row in event_rows(day, args.source)]
    axes = {
        "schema_version": "plumb.axis_manifest/v0",
        "id": label,
        "items": [{"id": row["label"], "role": "psp_solar_wind.mean_field_magnitude", "unit": "T",
                   "coordinate": f"window={ordinal}"} for ordinal, row in enumerate(rows, 1)],
    }
    axes_bytes = (json.dumps(axes, indent=2) + "\n").encode()
    table = {
        "schema_version": "plumb.table/v0", "id": label,
        "axis_manifest_sha256": sha256(axes_bytes).hexdigest(), "columns": COLUMNS, "rows": rows,
    }
    (args.destination / f"{label}.axes.json").write_bytes(axes_bytes)
    (args.destination / f"{label}.table.json").write_bytes((json.dumps(table, indent=2) + "\n").encode("utf-8"))


if __name__ == "__main__":
    main()
