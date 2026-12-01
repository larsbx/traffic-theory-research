#!/usr/bin/env python3
"""Rank the 11 Archimedean tilings and the 8 further Laves tilings as warehouse floors (not a proof).

For each tiling, with cells rescaled to mean area 1:

- ``w5``: Theorem W5, a proved bound on the storage area share of any accessible layout.
- ``lp``: Theorem W6, the sharper bound of a linear program over the aisle tree's edge orbits.
- ``lower``: the best storage area share found (CP-SAT) among *strip layouts*: aisle cells
  connected on an n×m torus of lattice cells and winding once around it. Repeated over the plane
  these are infinite aisle strips, joined by connectors at vanishing cost, so the share is
  attained in the limit. The certificate (torus, axis, aisle cells) is stored and re-checked by
  tests/test_tilings.py.
- ``detour``: mean ratio of graph distance (sum of centroid-to-centroid steps) to straight-line
  distance on an open floor, over targets in an annulus around every base cell — the W2 constant.
- degree and area ranges of the cells.

Writes docs/research/data/2026-12-01-warehouse-tilings.json.
"""
from __future__ import annotations

import heapq
import json
from pathlib import Path
import sys

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from warehouse.layout import charge_bound, is_accessible  # noqa: E402
from warehouse.optimize import lp_bound, max_storage  # noqa: E402
from warehouse.tilings import LAVES, PeriodicGraph, archimedean  # noqa: E402

OUT = ROOT / "docs/research/data/2026-12-01-warehouse-tilings.json"
MAX_CELLS, SECONDS = 150, 20


def dijkstra(nbrs: list[list[int]], length, source: int) -> np.ndarray:
    dist = np.full(len(nbrs), np.inf)
    dist[source] = 0.0
    heap = [(0.0, source)]
    while heap:
        d, c = heapq.heappop(heap)
        if d > dist[c]:
            continue
        for e in nbrs[c]:
            nd = d + length[c, e]
            if nd < dist[e]:
                dist[e] = nd
                heapq.heappush(heap, (nd, e))
    return dist


def detour(g: PeriodicGraph, cells: int = 4000) -> float:
    n = max(8, round((cells / g.k) ** 0.5))
    f = g.torus(n)
    length = {(c, d): float(np.linalg.norm(f.delta(c, d))) for c in range(f.n) for d in f.nbrs[c]}
    a, b = g.lattice
    side = n * abs(a[0] * b[1] - a[1] * b[0]) / max(np.linalg.norm(a), np.linalg.norm(b))   # torus width
    ratios = []
    for c in range(g.k):
        euclid = np.array([np.linalg.norm(f.delta(c, d)) for d in range(f.n)])
        ring = (euclid > 0.2 * side) & (euclid < 0.4 * side)
        ratios.append(float((dijkstra(f.nbrs, length, c)[ring] / euclid[ring]).mean()))
    return float(np.mean(ratios))


def strips(g: PeriodicGraph, alongs=(3, 4, 6), widest=4, cells=MAX_CELLS, seconds=SECONDS,
           best: dict | None = None) -> dict:
    best = best or {"share": 0.0}
    for axis in (0, 1):
        for along in alongs:
            for across in range(1, widest + 1):
                if g.k * along * across > cells:
                    continue
                f = g.torus(*((along, across) if axis == 0 else (across, along)))
                r = max_storage(f, seconds=seconds, workers=4, area=f.area, roots=tuple(range(g.k)),
                                links=f.links, wind=axis)
                assert is_accessible(f, r["aisle"]) and f.winds(r["aisle"], axis)
                if r["share"] > best["share"] + 1e-4:
                    best = {"share": round(r["share"], 4), "torus": list(f.sides), "axis": axis,
                            "optimal_on_torus": r["optimal"],
                            "aisle": [int(c) for c in np.flatnonzero(r["aisle"])]}
                    print("  ", best["share"], f.sides, axis, flush=True)
    return best


def row(kind: str, name: str, g: PeriodicGraph) -> dict:
    area = g.area / g.area.mean()
    res = {"family": kind, "tiling": name, "cells_per_period": g.k,
           "degree": sorted(set(g.degrees())), "area": [round(area.min(), 3), round(area.max(), 3)],
           "detour": round(detour(g), 4), "w5": round(charge_bound(f := g.torus(4), f.area), 4),
           "lp": round(lp_bound(g), 4), "lower": strips(g)}
    print(res["tiling"], res["detour"], res["lower"]["share"], res["lp"], flush=True)
    return res


def jobs() -> dict[str, tuple[str, PeriodicGraph]]:
    tilings = archimedean()
    out = {name: ("Archimedean", t.tiles()) for name, t in tilings.items()}
    out |= {f"{LAVES[name]} [{name}]": ("Laves", t.dual()) for name, t in tilings.items()
            if name not in ("3.3.3.3.3.3", "4.4.4.4", "6.6.6")}  # duals of regular tilings are regular
    return out


def main(argv: list[str]) -> None:
    """No arguments: the full sweep. ``--deep NAME...``: a wider strip search (along 1–8, across
    1–8, up to 200 cells, 60 s each) for the named rows of the existing data file."""
    if argv[:1] == ["--deep"]:
        for name in argv[1:]:
            print(name, flush=True)
            r = next(r for r in json.loads(OUT.read_text()) if r["tiling"] == name)
            lower = strips(jobs()[name][1], range(1, 9), 8, 200, 60, r["lower"])
            rows = json.loads(OUT.read_text())             # re-read: merge only this row
            next(r for r in rows if r["tiling"] == name)["lower"] = lower
            OUT.write_text(json.dumps(rows, indent=1) + "\n")
        return
    rows = []
    for name, (kind, g) in jobs().items():
        rows.append(row(kind, name, g))
        OUT.write_text(json.dumps(rows, indent=1) + "\n")     # incremental: the sweep takes a while


if __name__ == "__main__":
    main(sys.argv[1:])
