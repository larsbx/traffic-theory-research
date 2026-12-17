#!/usr/bin/env python3
"""Is the port the bottleneck under ABC slotting? Simulate (not prove) five layouts with more ports,
a wider cross aisle, a second cross aisle on the far side, one-way rows alternating east and west, and ABC or
port-balanced slotting, at a
digging cost of 10 steps per bin moved. Writes docs/research/data/2026-12-17-warehouse-ports.json."""
from __future__ import annotations

import json
from multiprocessing import Pool
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from warehouse.picking import hex_floor, simulate, square_floor  # noqa: E402

OUT = ROOT / "docs/research/data/2026-12-17-warehouse-ports.json"
LAYOUTS = [("comb", k) for k in (1, 2, 3, 4)] + [("hex", 0)]
CONFIGS = [  # (ports, sides, cross-aisle width, one-way mode: "", "rows" or "loop")
    (4, 1, 1, ""), (8, 1, 1, ""), (16, 1, 1, ""), (4, 1, 2, ""),
    (4, 2, 1, ""), (8, 2, 1, ""), (4, 2, 1, "rows"), (8, 2, 1, "rows")]
FLEETS, SLOTTING, HANDLING, TICKS, SEEDS = (16, 32, 48, 64), ("abc", "balanced"), 10, 10000, (0, 1)


def floor(layout, config):
    (kind, k), (ports, sides, cross, oneway) = layout, config
    kw = dict(ports=ports, sides=sides, cross=cross, oneway=oneway)
    return hex_floor(**kw) if kind == "hex" else square_floor(kind, k, **kw)


def run(job):
    layout, config, robots, sl = job
    f = floor(layout, config)
    t = sum(simulate(f, robots, TICKS, 1000, HANDLING, s, slotting=sl)["throughput"] for s in SEEDS) / len(SEEDS)
    return job, f.name, len(f.bins()), t


def main():
    jobs = [(l, c, r, sl) for l in LAYOUTS for c in CONFIGS for r in FLEETS for sl in SLOTTING]
    with Pool(4) as pool:
        res = pool.map(run, jobs)
    rows = [{"floor": name, "ports": c[0], "sides": c[1], "cross": c[2], "oneway": c[3], "robots": r, "slotting": sl,
             "bins": bins, "throughput": round(t, 1)} for (l, c, r, sl), name, bins, t in res]
    OUT.write_text(json.dumps(rows, indent=1) + "\n")
    print(len(rows), "rows")


if __name__ == "__main__":
    main()
