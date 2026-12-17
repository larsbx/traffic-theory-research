#!/usr/bin/env python3
"""Two-way aisles, one-way rows, or a one-way loop? Simulate (not prove) four layouts with cross
aisles on both sides and 8 ports, ABC slotting, 10 steps per bin moved, for head-on passing costs
from cheap (2 ticks) to near-impossible (30 ticks).
Writes docs/research/data/2026-12-17-warehouse-oneway.json."""
from __future__ import annotations

import json
from multiprocessing import Pool
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from warehouse.picking import hex_floor, simulate, square_floor  # noqa: E402

OUT = ROOT / "docs/research/data/2026-12-17-warehouse-oneway.json"
LAYOUTS = [("comb", 1), ("comb", 2), ("comb", 4), ("hex", 0)]
MODES, PASSING, FLEETS = ("", "rows", "loop"), (2, 5, 10, 30), (16, 32, 64)
TICKS, SEEDS = 8000, (0, 1)


def run(job):
    (kind, k), mode, passing, robots = job
    kw = dict(ports=8, sides=2, oneway=mode)
    f = hex_floor(**kw) if kind == "hex" else square_floor(kind, k, **kw)
    t = sum(simulate(f, robots, TICKS, 1000, 10, s, slotting="abc", passing=passing)["throughput"]
            for s in SEEDS) / len(SEEDS)
    return {"floor": f.name, "mode": mode or "two-way", "passing": passing, "robots": robots,
            "bins": len(f.bins()), "throughput": round(t, 1)}


def main():
    jobs = [(l, m, p, r) for l in LAYOUTS for m in MODES for p in PASSING for r in FLEETS]
    with Pool(4) as pool:
        rows = pool.map(run, jobs)
    OUT.write_text(json.dumps(rows, indent=1) + "\n")
    print(len(rows), "rows")


if __name__ == "__main__":
    main()
