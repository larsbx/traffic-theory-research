#!/usr/bin/env python3
"""Perimeter loop against the cross-aisle loop and two-way aisles: combs of lane depth 1 to 4 and hexagons,
with and without long passing bays, head-on passing costs 2 to 30. A simulation, not a proof.
Writes docs/research/data/2026-12-17-warehouse-perimeter.json."""
from __future__ import annotations

import json
from multiprocessing import Pool
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

from warehouse_bays import run  # noqa: E402  (same job shape and record)

OUT = ROOT / "docs/research/data/2026-12-17-warehouse-perimeter.json"
DEPTHS, MODES, BAYS = (0, 1, 2, 3, 4), ("", "loop", "perimeter"), ((0, 0), (12, 10))
PASSING, FLEETS = (2, 10, 30), (32, 64)


def main():
    jobs = [(k, m, b, p, r) for k in DEPTHS for m in MODES for b in BAYS for p in PASSING for r in FLEETS
            if k or not b[0]]                         # depth 0: hexagons, no bays
    with Pool(4) as pool:
        rows = pool.map(run, jobs)
    OUT.write_text(json.dumps(rows, indent=1) + "\n")
    print(len(rows), "rows")


if __name__ == "__main__":
    main()
