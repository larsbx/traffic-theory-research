#!/usr/bin/env python3
"""Challengers to aisles against standard aisle layouts on one 40 × 40 footprint (simulated, not proved).

Standard: single-depth racks (comb 1×1) and deep lanes (comb 1×2, 1×4), two-way aisles, cross aisles at
both ends, 1, 4 or 8 levels high (a bin on level l is lifted l levels; nothing is dug out of the way
except along a deep lane). Challengers: stack grids with robots on top (hexagonal and square, one-way lanes or two-way
open floor, stacks of 1, 4 and 8, lift λ = 0 or 2 ticks per bin height) and puzzle-based storage
(conveyor in every cell, chained or single moves). All robot floors use the reservation controller,
ABC slotting, 8 ports, 10 ticks to move one bin aside. Writes docs/research/data/2026-12-17-warehouse-challengers.json."""
from __future__ import annotations

import json
from multiprocessing import Pool
from dataclasses import replace
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from warehouse.picking import hex_stack_grid, simulate_reserved, square_floor, square_stack_grid  # noqa: E402
from warehouse.puzzle import grid, simulate_puzzle  # noqa: E402

OUT = ROOT / "docs/research/data/2026-12-17-warehouse-challengers.json"
TICKS, WARMUP, HANDLING, FLEETS = 3000, 1000, 10, (32, 64)
SPREAD = (1, 2)   # extra seeds for the head-to-head rows (64 movers)
GRIDS = {"hexagonal": hex_stack_grid, "square": square_stack_grid}


def run(job):
    kind, *p, seed = job
    if kind == "puzzle":
        escorts, inflight, chain = p
        g = grid()
        r = simulate_puzzle(g, escorts, TICKS, WARMUP, seed, chain=chain, inflight=inflight)
        return {"design": "puzzle", "seed": seed, "variant": "chained" if chain else "single moves", "escorts": escorts,
                "movers": inflight * len(g.ports), "bins": r["bins"], "throughput": round(r["throughput"], 1),
                "actuators": f"{g.n} conveyor modules"}
    if kind == "racks":
        k, levels, lift, robots = p
        f = replace(square_floor("comb", k, ports=8, sides=2), levels=levels)
        extra = {"depth": k, "levels": levels, "lift": lift}
    else:
        shape, stack, lift, lanes, robots = p
        f = GRIDS[shape](stack=stack, lanes=lanes)
        extra = {"shape": shape, "stack": stack, "lift": lift, "lanes": lanes}
    r = simulate_reserved(f, robots, TICKS, WARMUP, HANDLING, seed, slotting="abc", lift=lift)
    return {"design": kind, **extra, "seed": seed, "movers": robots, "bins": len(f.slots()),
            "throughput": round(r["throughput"], 1), "actuators": f"{robots} robots"}


def jobs():
    yield from (j + (0,) for j in configs())
    yield from (j + (s,) for j in configs() if head_to_head(j) for s in SPREAD)


def head_to_head(j):
    if j[0] == "puzzle":
        return j[1:] == (80, 8, True)
    return j[-1] == 64 and ((j[1] == 1 or j[2:4] == (1, 0)) if j[0] == "racks" else j[4] == "open")


def configs():
    yield from (("puzzle", e, i, c) for e in (16, 40, 80, 160, 320) for i in (4, 8) for c in (True, False))
    yield from (("racks", k, h, lam, n) for k in (1, 2, 4) for h in (1, 4, 8) for lam in (0, 2) for n in FLEETS)
    yield from (("stack grid", s, h, lam, lanes, n) for s in GRIDS for h in (1, 4, 8) for lam in (0, 2)
                for lanes in ("oneway", "open") for n in FLEETS)


def main():
    rows = json.loads(OUT.read_text()) if OUT.exists() else []
    done = {json.dumps(r["job"]) for r in rows}
    todo = [j for j in jobs() if json.dumps(list(j)) not in done]
    with Pool(4) as pool:  # saved after every job; a rerun skips finished jobs
        for job, row in pool.imap_unordered(tagged_run, todo, chunksize=1):
            rows.append({"job": list(job), **row})
            OUT.write_text(json.dumps(sorted(rows, key=lambda r: json.dumps(r["job"])), indent=1) + "\n")
            print(len(rows), job, row["bins"], row["throughput"], flush=True)


def tagged_run(job):
    return job, run(job)


if __name__ == "__main__":
    main()
