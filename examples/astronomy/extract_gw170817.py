#!/usr/bin/env python3
"""Project the four byte-pinned LIGO P1700296-v5 figure files onto exact sample counts."""

import argparse
from bisect import bisect_right
import csv
from decimal import Decimal
import hashlib
import json
from pathlib import Path


SOURCE = "https://dcc.ligo.org/public/0145/P1700296/005/"
HASHES = {
    "Figure1.csv": "d1901efa8c4a76b5045e86c19be208f6f0a94256ee9b5c6423908fe5de3c77d2",
    "Figure2.csv": "aae86e0a84a43804e04de21f4316abc9baec02b1f244dd840fee43a3c883218d",
    "Figure3.csv": "49f4c261d309702267860718b740d77931e89b6200271768cc12924d6dc7b6fc",
    "ExtendedDataFigure2.csv": "1f33c087c1d9304cef2bb48548856f32f6dea09fd313004cba6e0775c5d26136",
}
CUTS = {
    "planck_low": Decimal("-0.951"),
    "planck_high": Decimal("-0.944"),
    "shoes_low": Decimal("-0.905"),
    "shoes_high": Decimal("-0.898"),
}


def read_samples(directory, name):
    path = directory / name
    if hashlib.sha256(path.read_bytes()).hexdigest() != HASHES[name]:
        raise ValueError(f"SHA-256 mismatch for {SOURCE}{name}")
    with path.open(newline="", encoding="ascii") as stream:
        return list(csv.DictReader(stream))


def write_json(path, data):
    content = json.dumps(data, indent=2) + "\n"
    path.write_bytes(content.encode("ascii"))
    return hashlib.sha256(content.encode("ascii")).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source_dir", type=Path, help=f"Directory containing the CSVs from {SOURCE}")
    parser.add_argument("data_dir", type=Path, help="Output directory for the Plumb artifacts")
    args = parser.parse_args()

    marginal = read_samples(args.source_dir, "Figure1.csv")
    joint = read_samples(args.source_dir, "Figure2.csv")
    alternatives = read_samples(args.source_dir, "ExtendedDataFigure2.csv")
    inclination = read_samples(args.source_dir, "Figure3.csv")
    if not len(marginal) == len(joint) == len(alternatives) == 131072 or len(inclination) != 6520:
        raise ValueError("Unexpected number of posterior draws")
    if any(
        row["H0_samples"] != h0["H0_samples"] or row["H0_samples"] != alternative["H0_samples"]
        for row, h0, alternative in zip(joint, marginal, alternatives, strict=True)
    ):
        raise ValueError("The original H0 draw sequence differs between the figure files")

    # Preserve the rounded paper HPD endpoints. Use 0.05 km/s/Mpc bins near
    # the narrower Planck prior and 0.10 elsewhere in [63, 85].
    edges = [Decimal(48), Decimal(62)]
    edges.extend(Decimal(centi) / 100 for centi in range(6300, 6500, 10))
    edges.extend(Decimal(centi) / 100 for centi in range(6500, 7100, 5))
    edges.extend(Decimal(centi) / 100 for centi in range(7100, 8501, 10))
    edges.append(Decimal(222))
    counts = [[0] * (1 + len(CUTS)) for _ in range(len(edges) - 1)]
    for draw in joint:
        h0 = Decimal(draw["H0_samples"])
        cosiota = Decimal(draw["cosiota_samples"])
        if not edges[0] <= h0 < edges[-1] or not -1 <= cosiota <= 1:
            raise ValueError("Posterior draw outside the projection domain")
        row = counts[bisect_right(edges, h0) - 1]
        row[0] += 1
        for index, cut in enumerate(CUTS.values(), start=1):
            row[index] += cosiota <= cut

    items = []
    rows = []
    columns = ["lo", "hi", "draws", *CUTS]
    for index, row in enumerate(counts):
        label = f"h0_{index:03}"
        lo, hi = edges[index : index + 2]
        items.append(
            {
                "id": label,
                "role": "siren.h0_bin_count",
                "unit": "Dimensionless",
                "coordinate": f"H0 in [{lo},{hi}) km/s/Mpc",
            }
        )
        rows.append(
            {"label": label, "values": dict(zip(columns, map(str, [lo, hi, *row]), strict=True))}
        )

    axis_hash = write_json(
        args.data_dir / "gw170817_h0_bins.axes.json",
        {"schema_version": "plumb.axis_manifest/v1", "id": "gw170817_h0_bins", "items": items},
    )
    write_json(
        args.data_dir / "gw170817_h0_bins.table.json",
        {
            "schema_version": "plumb.table/v1",
            "id": "gw170817_h0_bins",
            "axis_manifest_sha256": axis_hash,
            "columns": columns,
            "rows": rows,
        },
    )
    for name, cut in CUTS.items():
        column = f"{name.split('_')[0]}_cosiota_samples"
        below = sum(Decimal(draw[column]) <= cut for draw in inclination)
        print(f"{name}: {below}/{len(inclination)} Fig. 3 draws at or below {cut}")


if __name__ == "__main__":
    main()
