#!/usr/bin/env python3
"""Simulate robot picking on ten floor layouts of the same 40×40 footprint (a simulation, not a
proof): comb 1×k for k = 1…6 (k = 1 is aisle rows on unit squares), basketweave 1×k for k = 2…4,
and hexagons. For each floor, fleet size and handling cost, record picks per 1000 time units and
the mean cycle time, under random and ABC slotting (fast movers in the bins
cheapest to reach from the ports). Writes docs/research/data/2026-12-17-warehouse-picking.json."""
from __future__ import annotations

import json
from multiprocessing import Pool
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from warehouse.picking import hex_floor, simulate, square_floor  # noqa: E402

OUT = ROOT / "docs/research/data/2026-12-17-warehouse-picking.json"
FLEETS, HANDLING, SLOTTING, TICKS, SEEDS = (1, 2, 4, 8, 16, 32), (1, 10), ("random", "abc"), 12000, (0, 1)


def floors():
    return ([square_floor("comb", k) for k in range(1, 7)]
            + [square_floor("basketweave", k) for k in (2, 3, 4)] + [hex_floor()])


def run(job):
    i, robots, h, sl = job
    f = floors()[i]
    rs = [simulate(f, robots, TICKS, 1000, h, seed, slotting=sl) for seed in SEEDS]
    return i, robots, h, sl, sum(r["throughput"] for r in rs) / len(rs), sum(r["cycle"] for r in rs) / len(rs)


def main():
    fl = floors()
    jobs = [(i, r, h, sl) for i in range(len(fl)) for r in FLEETS for h in HANDLING for sl in SLOTTING]
    with Pool(4) as pool:
        results = pool.map(run, jobs)
    rows = []
    for i, f in enumerate(fl):
        bins = f.bins()
        rows.append({"floor": f.name, "units": f.n, "bins": len(bins),
                     "mean_depth": round(sum(b[2] for b in bins) / len(bins), 3),
                     "runs": [{"robots": r, "handling": h, "slotting": sl, "throughput": round(t, 2),
                               "cycle": round(c, 1)} for j, r, h, sl, t, c in results if j == i]})
        print(rows[-1]["floor"], rows[-1]["bins"], [(r["robots"], r["handling"], r["slotting"], r["throughput"]) for r in rows[-1]["runs"]], flush=True)
    OUT.write_text(json.dumps(rows, indent=1) + "\n")


if __name__ == "__main__":
    main()
