#!/usr/bin/env python3
"""Where robot time goes: racks (static slotting) against the square stack grid (dynamic slotting),
4 to 16 high, seed 0 of the indexed sweep (simulated, not proved). For each run: picks, robot-ticks
after warm-up spent driving, digging, waiting on a route and at a port, and every robot's cell and
state for the first WINDOW ticks after warm-up, with the floor needed to draw them.
Writes docs/research/data/2026-12-18-warehouse-robot-time.json."""
from __future__ import annotations

import json
from multiprocessing import Pool
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "scripts"))

from warehouse.picking import simulate_reserved  # noqa: E402
from warehouse_indexed import BUDGET, DESIGNS, HANDLING, HEIGHTS, LIFT, ROBOTS  # noqa: E402

OUT = ROOT / "docs/research/data/2026-12-18-warehouse-robot-time.json"
TICKS, WARMUP, WINDOW = 3000, 1000, 120
JOBS = [(d, h, s) for h in HEIGHTS for d, s in (("racks", "abc"), ("square", "dynamic"))]


def floor_map(f) -> dict:
    xy = [(round(float(x) - 0.5), round(float(y) - 0.5)) for x, y in f.pos]
    kind = "".join("p" if u in f.ports else "a" if not f.stack and f.aisle[u] else "s" for u in range(f.n))
    return {"cells": xy, "kind": kind}


def run(job):
    design, h, slotting = job
    f, stats = DESIGNS[design](h), {}
    r = simulate_reserved(f, ROBOTS, TICKS, WARMUP, HANDLING, 0, record=WARMUP + WINDOW, slotting=slotting,
                          lift=LIFT, budget=BUDGET, stats=stats)
    return {"design": design, "height": h, "slotting": slotting, "throughput": r["throughput"],
            "time": stats["time"], "window": {"at": r["frames"][WARMUP:], "state": stats["states"][WARMUP:]},
            "floor": floor_map(f)}


if __name__ == "__main__":
    with Pool(4) as p:
        rows = p.map(run, sorted(JOBS, key=lambda j: -j[1]), chunksize=1)
    OUT.write_text(json.dumps(sorted(rows, key=lambda r: (r["height"], r["design"])), separators=(",", ":")) + "\n")
    for r in rows:
        tot = sum(r["time"].values())
        print(r["design"], r["height"], round(r["throughput"]), {k: round(v / tot, 3) for k, v in r["time"].items()})
