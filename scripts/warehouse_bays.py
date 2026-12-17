#!/usr/bin/env python3
"""Passing bays: do short second lanes beside the aisle, which let robots get round a robot
digging out a bin, pay for the bins they cost? Simulate (not prove) combs of lane depth 2 to 4,
cross aisles on both sides, 8 ports, ABC slotting, 10 steps per bin moved.
Writes docs/research/data/2026-12-17-warehouse-bays.json."""
from __future__ import annotations

import json
from multiprocessing import Pool
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from warehouse.picking import hex_floor, simulate, square_floor  # noqa: E402

OUT = ROOT / "docs/research/data/2026-12-17-warehouse-bays.json"
DEPTHS, MODES = (2, 3, 4), ("", "rows", "loop")
BAYS = ((0, 0), (8, 3), (8, 6), (12, 10))           # (spacing, length); (0, 0) is no bays
PASSING, FLEETS = (2, 10, 30), (32, 64)
TICKS, SEEDS = 8000, (0, 1)


def run(job):
    k, mode, (m, L), passing, robots = job
    kw = dict(ports=8, sides=2, oneway=mode)                 # depth k = 0 stands for the hexagon floor
    f = hex_floor(**kw) if k == 0 else square_floor("comb", k, bays=m, bay_len=L or 3, **kw)
    rs = [simulate(f, robots, TICKS, 1000, 10, s, slotting="abc", passing=passing, detour=bool(m))
          for s in SEEDS]
    mean = lambda key: sum(r[key] for r in rs) / len(rs)
    return {"floor": f.name, "mode": mode or "two-way", "bays": m, "bay_len": L, "passing": passing,
            "robots": robots, "bins": len(f.bins()), "throughput": round(mean("throughput"), 1),
            "swaps": round(mean("swaps")), "behind_busy": round(mean("behind_busy")), "detours": round(mean("detours"))}


def main():
    jobs = [(k, m, b, p, r) for k in DEPTHS for m in MODES for b in BAYS for p in PASSING for r in FLEETS]
    with Pool(4) as pool:
        rows = pool.map(run, jobs)
    OUT.write_text(json.dumps(rows, indent=1) + "\n")
    print(len(rows), "rows")


if __name__ == "__main__":
    main()
