"""Aisle/storage layouts on a floor: accessibility, the W1 density bound, constructions, travel.

A layout is a boolean array over the cells: True for aisle, False for storage. It is
*accessible* if the aisle cells are connected and every storage cell touches an aisle cell.
"""
from __future__ import annotations

from collections import deque

import numpy as np

from warehouse.lattice import Floor


def bfs(f: Floor, aisle: np.ndarray, source: int) -> np.ndarray:
    """Hop distances from ``source`` through aisle cells (−1 if unreachable)."""
    dist = np.full(f.n, -1)
    dist[source] = 0
    queue = deque([source])
    while queue:
        c = queue.popleft()
        for d in f.nbrs[c]:
            if aisle[d] and dist[d] < 0:
                dist[d] = dist[c] + 1
                queue.append(d)
    return dist


def is_accessible(f: Floor, aisle: np.ndarray) -> bool:
    cells = np.flatnonzero(aisle)
    if cells.size == 0:
        return False
    if (bfs(f, aisle, int(cells[0]))[aisle] < 0).any():
        return False
    return all(aisle[c] or any(aisle[d] for d in f.nbrs[c]) for c in range(f.n))


def storage_count(aisle: np.ndarray) -> int:
    return int((~np.asarray(aisle)).sum())


def density_bound(f: Floor, aisles: int) -> int:
    """Theorem W1: an accessible layout with ``aisles`` aisle cells has at most k(|A| − 1) + Δ
    storage cells, where k = Δ − 2 − t."""
    return f.branching * (aisles - 1) + f.degree


def connector_columns(f: Floor, count: int) -> tuple[int, ...]:
    """``count`` connector columns spread evenly from the left edge to the right edge (pairs of
    columns on ``tri``, where vertical adjacency alternates)."""
    last = f.w - 2 if f.name == "tri" else f.w - 1
    xs = sorted({round(i * last / max(count - 1, 1)) for i in range(count)}) if count > 1 else [0]
    return tuple(sorted({c for x in xs for c in ((x, x + 1) if f.name == "tri" else (x,))}))


def parallel_aisles(f: Floor, spacing: int, connectors: tuple[int, ...] | None = None) -> np.ndarray:
    """Aisle rows every ``spacing`` rows (and the top row if it would be cut off), joined by
    connector columns: column 0 on square and hex floors, columns 0 and 1 on triangular floors,
    where vertical adjacency alternates."""
    connectors = connectors if connectors is not None else ((0, 1) if f.name == "tri" else (0,))
    aisle = np.zeros((f.h, f.w), bool)
    aisle[::spacing] = True
    if (f.h - 1) % spacing:
        aisle[-1] = True
    aisle[:, list(connectors)] = True
    return aisle.ravel()


def travel_stats(f: Floor, aisle: np.ndarray, dock: int, samples: int | None = None,
                 radius: float | None = None) -> dict:
    """Shortest travel from ``dock`` to storage (or, on an all-aisle floor, to every cell),
    moving through aisle cells, in physical length. ``detour`` is the mean ratio of travel to
    straight-line distance over targets at distance between radius/4 and radius."""
    dist = bfs(f, aisle, dock)
    targets = np.flatnonzero(~aisle) if (~aisle).any() else np.arange(f.n)
    hops = np.array([dist[c] if aisle[c] else min((dist[d] for d in f.nbrs[c] if aisle[d] and dist[d] >= 0),
                                                   default=-1) + 1 for c in targets])
    reach = hops > 0
    targets, hops = targets[reach], hops[reach]
    length = hops * f.step
    euclid = np.linalg.norm(f.pos[targets] - f.pos[dock], axis=1)
    radius = radius if radius is not None else 0.45 * min(np.ptp(f.pos[:, 0]), np.ptp(f.pos[:, 1]))
    ring = (euclid >= radius / 4) & (euclid <= radius)
    return {"mean": float(length.mean()), "max": float(length.max()), "targets": int(targets.size),
            "detour": float((length[ring] / euclid[ring]).mean())}


def directed_girth(edges: set[tuple[int, int]]) -> int | None:
    """Length of the shortest directed cycle (None if acyclic)."""
    out: dict[int, list[int]] = {}
    for a, b in edges:
        out.setdefault(a, []).append(b)
    best = None
    for root in out:
        dist, queue = {root: 0}, deque([root])
        while queue:
            c = queue.popleft()
            for d in out.get(c, []):
                if d == root:
                    best = dist[c] + 1 if best is None else min(best, dist[c] + 1)
                elif d not in dist:
                    dist[d] = dist[c] + 1
                    queue.append(d)
    return best


def one_way(f: Floor, spacing: int, connectors: tuple[int, ...]) -> set[tuple[int, int]]:
    """Orient a parallel-aisle layout on a square or hex floor as a one-way network: the bottom
    aisle row runs east, rows alternate, the top row runs west; connector columns alternate
    south and north starting from the west edge. Edges join adjacent aisle cells along a road."""
    assert f.name in ("square", "hex")
    aisle = parallel_aisles(f, spacing, connectors).reshape(f.h, f.w)
    rows = [y for y in range(f.h) if aisle[y].all()]
    edges = set()
    for i, y in enumerate(rows):
        step = -1 if (i % 2 or y == rows[-1]) else 1
        for x in range(f.w):
            if 0 <= x + step < f.w:
                edges.add((f.index(x, y), f.index(x + step, y)))
    for j, x in enumerate(connectors):
        step = -1 if j % 2 == 0 else 1
        for y in range(f.h):
            if 0 <= y + step < f.h and aisle[y, x] and aisle[y + step, x]:
                edges.add((f.index(x, y), f.index(x, y + step)))
    return edges


def digraph_distances(n: int, edges: set[tuple[int, int]], source: int) -> np.ndarray:
    out: dict[int, list[int]] = {}
    for a, b in edges:
        out.setdefault(a, []).append(b)
    dist = np.full(n, -1)
    dist[source] = 0
    queue = deque([source])
    while queue:
        c = queue.popleft()
        for d in out.get(c, []):
            if dist[d] < 0:
                dist[d] = dist[c] + 1
                queue.append(d)
    return dist


def bottleneck_lanes(f: Floor, aisle: np.ndarray) -> int:
    """Fewest lanes across any horizontal cut: the smaller of the aisle-to-aisle adjacencies
    between rows y and y + 1 and the aisle cells of either row, minimised over y. Every robot
    crossing the cut passes through such a cell, and a cell is entered at most once per two
    ticks (a cell vacated in a tick cannot be entered in that tick), so throughput across the
    cut is at most half this number per tick."""
    grid = aisle.reshape(f.h, f.w)
    best = f.n
    for y in range(f.h - 1):
        edges = sum(1 for x in range(f.w) for d in f.nbrs[f.index(x, y)]
                    if f.coords(d)[1] == y + 1 and grid[y, x] and aisle[d])
        best = min(best, edges, int(grid[y].sum()), int(grid[y + 1].sum()))
    return best


def charge_bound(f, area: np.ndarray | None = None) -> float:
    """Theorem W5 (W1 for any cells): every accessible layout has storage area share at most
    1 − min a(v) / a(N(v) ∖ N[u]) over adjacent cells u, v, up to the root's O(1) term. With unit
    areas this is k/(k + 1), k = max deg(v) − 2 − |N(u) ∩ N(v)|."""
    a = np.ones(f.n) if area is None else np.asarray(area)
    reach = ((v, f.nbr_sets[v] - f.nbr_sets[u] - {u}) for u in range(f.n) for v in f.nbrs[u])
    return 1 - min(a[v] / sum(a[w] for w in q) for v, q in reach if q)
