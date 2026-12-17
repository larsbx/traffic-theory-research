#!/usr/bin/env python3
"""Lift time and a reservation controller, simulated (not proved). The hexagonal stack grid with
stacks of 1, 4 and 16 bins and lift λ = 0 or 2 steps per bin height, under local rules (detours and the
15-tick escape) or the reservation controller; and the aisle floors (no lift: bins at floor level)
under the same controller. ABC slotting, 10 steps per bin moved, 8 ports.
Writes docs/research/data/2026-12-17-warehouse-controller.json."""
from __future__ import annotations

import json
from multiprocessing import Pool
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from warehouse.picking import hex_floor, hex_stack_grid, simulate, simulate_reserved, square_floor  # noqa: E402

OUT = ROOT / "docs/research/data/2026-12-17-warehouse-controller.json"
STACKS, LIFTS, FLEETS, TICKS, SEEDS = (1, 4, 16), (0, 2), (32, 64), 3000, (0,)
AISLES = [("comb", k, mode) for k in (1, 2, 4) for mode in ("", "perimeter")] + [("hex", 0, ""), ("hex", 0, "perimeter")]


def floor(job):
    kind, k, mode = job
    if kind == "stack":
        return hex_stack_grid(stack=k)
    kw = dict(ports=8, sides=2, oneway=mode)
    return hex_floor(**kw) if kind == "hex" else square_floor("comb", k, **kw)


def run(job):
    layout, lift, control, robots = job
    f = floor(layout)
    sim = (lambda s: simulate_reserved(f, robots, TICKS, 1000, 10, s, slotting="abc", lift=lift)) if control == "reserved" \
        else (lambda s: simulate(f, robots, TICKS, 1000, 10, s, slotting="abc", lift=lift, passing=30, detour=True))
    rs = [sim(s) for s in SEEDS]
    return {"floor": f.name.replace("hexagons", "hexagon aisle rows"), "kind": layout[0], "depth": layout[1],
            "traffic": layout[2] or ("lanes" if layout[0] == "stack" else "two-way"), "lift": lift,
            "control": control, "robots": robots, "bins": len(f.bins()),
            "throughput": round(sum(r["throughput"] for r in rs) / len(rs), 1),
            "late_picks": sum(r["late_picks"] for r in rs)}


def main():
    jobs = [(("stack", h, ""), lam, c, n) for h in STACKS for lam in LIFTS for c in ("local", "reserved") for n in FLEETS]
    jobs += [(a, 0, "reserved", n) for a in AISLES for n in FLEETS]
    rows = []
    with Pool(4) as pool:  # written after every job, so a stopped sweep keeps what it finished
        for row in pool.imap_unordered(run, sorted(jobs, key=lambda j: -j[3]), chunksize=1):
            rows.append(row)
            OUT.write_text(json.dumps(sorted(rows, key=lambda r: (r["kind"], r["depth"], r["traffic"], r["lift"], r["control"], r["robots"])), indent=1) + "\n")
            print(len(rows), row["floor"], row["lift"], row["control"], row["robots"], row["throughput"], flush=True)


if __name__ == "__main__":
    main()
