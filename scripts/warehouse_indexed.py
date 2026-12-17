#!/usr/bin/env python3
"""Static against dynamic slotting, racks against stack grids, 4 to 16 high (simulated, not proved).

Dynamic slotting (``IndexedStore``) uses the bin index: picked bins return to the top of the stack
with room nearest a port (racks: the cheapest free slot) and dug-out bins stay on neighbouring
stacks; 5% of slots are left empty. Static slotting puts every bin back where it was. Same footprint,
64 robots, reservation controller with a search budget of 50 000 states, λ = 2, h = 10, ABC demand.
Writes docs/research/data/2026-12-17-warehouse-indexed.json, resuming from finished jobs."""
from __future__ import annotations

import json
from dataclasses import replace
from multiprocessing import Pool
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from warehouse.picking import SPARE, hex_stack_grid, simulate_reserved, square_floor, square_stack_grid  # noqa: E402

OUT = ROOT / "docs/research/data/2026-12-17-warehouse-indexed.json"
HEIGHTS, SEEDS, ROBOTS, LIFT, HANDLING, BUDGET = (4, 8, 16), (0, 1, 2), 64, 2, 10, 50_000
DESIGNS = {"racks": lambda h: replace(square_floor("comb", 1, ports=8, sides=2), levels=h),
           "hexagonal": lambda h: hex_stack_grid(stack=h, lanes="open"),
           "square": lambda h: square_stack_grid(stack=h, lanes="open")}


def jobs():
    for seed in SEEDS:                                    # every configuration once before any repeat
        for design in DESIGNS:
            if design == "square" and seed:               # squares trail hexagons throughout: seed 0 only
                continue
            for h in HEIGHTS:
                for slotting in ("abc", "dynamic"):
                    yield design, h, slotting, seed


def run(job):
    design, h, slotting, seed = job
    f = DESIGNS[design](h)
    r = simulate_reserved(f, ROBOTS, 3000, 1000, HANDLING, seed, slotting=slotting, lift=LIFT, budget=BUDGET)
    slots = len(f.slots())
    bins = slots - round(SPARE * slots) if slotting == "dynamic" else slots
    return {"job": list(job), "design": design, "height": h, "slotting": "dynamic" if slotting == "dynamic" else "static",
            "seed": seed, "bins": bins, "throughput": round(r["throughput"], 1)}


def main():
    rows = json.loads(OUT.read_text()) if OUT.exists() else []
    done = {tuple(r["job"]) for r in rows}
    todo = [j for j in jobs() if j not in done]
    with Pool(4) as pool:
        for row in pool.imap_unordered(run, todo, chunksize=1):
            rows.append(row)
            OUT.write_text(json.dumps(sorted(rows, key=lambda r: r["job"]), indent=1) + "\n")
            print(len(rows), row["job"], row["bins"], row["throughput"], flush=True)


if __name__ == "__main__":
    main()
