#!/usr/bin/env python3
"""Compare warehouse floors of square, hexagonal and triangular cells (not a proof).

For each lattice, parallel aisles at the densest spacing (k + 1) with 1, 2, 3, 4 or 6 connector
columns, on a floor of about 3600 unit-area cells with the dock at the middle of the bottom
edge: storage share, mean and worst travel to storage, the fewest lanes across a horizontal cut, and for
one-way versions the shortest directed loop (the least gridlock) and the mean round trip.
Writes docs/research/data/2026-11-30-warehouse-layouts.json.
"""
from __future__ import annotations

import json
from pathlib import Path
import sys

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from warehouse.lattice import LATTICES, Floor  # noqa: E402
from warehouse.layout import (  # noqa: E402
    bottleneck_lanes, connector_columns, digraph_distances, directed_girth, is_accessible, one_way,
    parallel_aisles, storage_count, travel_stats,
)

SIZE = 60
OUT = ROOT / "docs/research/data/2026-11-30-warehouse-layouts.json"


def row(name: str, count: int) -> dict:
    f = Floor(name, SIZE, SIZE + 1)
    spacing = f.branching + 1
    connectors = connector_columns(f, count)
    aisle = parallel_aisles(f, spacing, connectors)
    assert is_accessible(f, aisle)
    dock = f.index(f.w // 2, 0)
    t = travel_stats(f, aisle, dock)
    result = {"lattice": name, "connectors": count, "storage_share": round(storage_count(aisle) / f.n, 4),
              "mean_travel": round(t["mean"], 2), "max_travel": round(t["max"], 2),
              "bottleneck_lanes": bottleneck_lanes(f, aisle), "two_way_least_gridlock": 2}
    if name != "tri" and count >= 2:
        edges = one_way(f, spacing, connectors)
        out = digraph_distances(f.n, edges, dock)
        back = digraph_distances(f.n, {(b, a) for a, b in edges}, dock)
        cells = np.flatnonzero(aisle)
        if (out[cells] >= 0).all() and (back[cells] >= 0).all():
            targets = np.flatnonzero(~aisle)
            trips = [min(out[d] + back[d] for d in f.nbrs[c] if aisle[d]) + 2 for c in targets]
            result["one_way_least_gridlock"] = directed_girth(edges)
            result["one_way_mean_round_trip"] = round(float(np.mean(trips)) * f.step, 2)
        result["two_way_mean_round_trip"] = round(2 * t["mean"], 2)
    return result


def stack_vs_aisle(rows: list[dict], open_floor: dict) -> list[dict]:
    """Model W4 (not a theorem). N bins; aisle racks of height H on the best square layout with
    3 connectors (every bin directly reachable), against stacks of height H filling the whole
    floor with robots driving on top (square or hex cells), where a random bin lies under
    (H - 1)/2 others on average and each relocation costs tau cell-times. Travel scales as
    c*sqrt(area) with c measured on the 60x61 floor; times are per retrieval, out and back."""
    n_cells = SIZE * (SIZE + 1)
    aisle = next(r for r in rows if r["lattice"] == "square" and r["connectors"] == 3)
    c_aisle = aisle["mean_travel"] / n_cells ** 0.5
    share = aisle["storage_share"]
    c_open = {k: v["mean_travel"] / n_cells ** 0.5 for k, v in open_floor.items()}
    out = []
    for bins in (10_000, 100_000, 1_000_000):
        for height in (4, 8, 16):
            for tau in (1, 5, 20):
                t_aisle = 2 * c_aisle * (bins / (height * share)) ** 0.5
                t_stack = {k: 2 * c_open[k] * (bins / height) ** 0.5 + tau * (height - 1) / 2
                           for k in ("square", "hex")}
                out.append({"bins": bins, "height": height, "tau": tau,
                            "aisle_time": round(t_aisle, 1), "aisle_floor": round(bins / (height * share)),
                            "stack_time_square": round(t_stack["square"], 1),
                            "stack_time_hex": round(t_stack["hex"], 1), "stack_floor": round(bins / height)})
    return out


def main() -> None:
    rows = [row(name, c) for name in LATTICES for c in (1, 2, 3, 4, 6)]
    open_floor = {}
    for name in LATTICES:
        f = Floor(name, SIZE, SIZE + 1)
        t = travel_stats(f, np.ones(f.n, bool), f.index(f.w // 2, 0))
        open_floor[name] = {"mean_travel": round(t["mean"], 2), "max_travel": round(t["max"], 2)}
    regimes = stack_vs_aisle(rows, open_floor)
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps({"size": SIZE, "layouts": rows, "open_floor": open_floor,
                               "stack_vs_aisle": regimes}, indent=1) + "\n")
    for r in regimes:
        print(r)
    for r in rows:
        print(r)
    print(open_floor)


if __name__ == "__main__":
    main()
