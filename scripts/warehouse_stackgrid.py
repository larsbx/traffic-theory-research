#!/usr/bin/env python3
"""The hexagonal stack grid, simulated (not proved): every cell a stack, robots on top on alternating
one-way lanes along three axes and a ring road, 8 ports on the ring. Stacks of 1 to 16 bins, ABC
slotting, 10 steps per bin moved, the same robot model as the aisle layouts.
Writes docs/research/data/2026-12-17-warehouse-stackgrid.json."""
from __future__ import annotations

import json
from multiprocessing import Pool
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from warehouse.picking import hex_stack_grid, simulate  # noqa: E402

OUT = ROOT / "docs/research/data/2026-12-17-warehouse-stackgrid.json"
STACKS, FLEETS, TICKS, SEEDS = (1, 2, 4, 8, 16), (16, 32, 64), 8000, (0, 1)


def run(job):
    stack, robots = job
    f = hex_stack_grid(stack=stack)
    rs = [simulate(f, robots, TICKS, 1000, 10, s, slotting="abc", passing=30, detour=True) for s in SEEDS]
    mean = lambda key: sum(r[key] for r in rs) / len(rs)
    return {"floor": f.name, "stack": stack, "robots": robots, "bins": len(f.bins()),
            "throughput": round(mean("throughput"), 1), "swaps": round(mean("swaps")),
            "behind_busy": round(mean("behind_busy")), "detours": round(mean("detours"))}


def main():
    with Pool(4) as pool:
        rows = pool.map(run, [(h, r) for h in STACKS for r in FLEETS])
    OUT.write_text(json.dumps(rows, indent=1) + "\n")
    print(len(rows), "rows")


if __name__ == "__main__":
    main()
