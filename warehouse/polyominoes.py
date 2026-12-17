"""Periodic tilings by polyominoes (unions of unit squares), not necessarily edge-to-edge.

A tiling is given by its period (P, Q) and its base tiles, each a list of unit squares (x, y);
squares are read modulo the period. Two tiles touch iff they share a boundary segment of positive
length, i.e. some square of one is 4-adjacent to some square of the other. The cycles of tiles
around each grid point where three or more tiles meet feed the LP of Theorem W6.
"""
from __future__ import annotations

import numpy as np

from warehouse.tilings import Off, PeriodicGraph


def polyomino_tiling(name: str, period: tuple[int, int], tiles: list[list[tuple[int, int]]]
                     ) -> PeriodicGraph:
    P, Q = period
    owner: dict[tuple[int, int], tuple[int, Off]] = {}      # base square -> (tile, its offset)
    for t, squares in enumerate(tiles):
        for x, y in squares:
            base = (x % P, y % Q)
            assert base not in owner, f"tile {t} overlaps at {base}"
            owner[base] = (t, (x // P, y // Q))
    assert len(owner) == P * Q, "tiles do not cover the period"

    def at(x: int, y: int) -> tuple[int, Off]:
        """Tile covering square (x, y) of the plane, as (base tile, lattice offset)."""
        t, o = owner[x % P, y % Q]
        return t, (x // P - o[0], y // Q - o[1])

    def step(a: tuple[int, Off], b: tuple[int, Off]) -> tuple[int, int, Off]:
        return a[0], b[0], (b[1][0] - a[1][0], b[1][1] - a[1][1])

    edges = {step(at(x, y), at(x + dx, y + dy))
             for x, y in owner for dx, dy in ((1, 0), (0, 1), (-1, 0), (0, -1))
             if at(x, y) != at(x + dx, y + dy)}
    cycles = []
    for x, y in owner:                        # grid point (x, y): squares NE, NW, SW, SE (ccw)
        around = [at(x, y), at(x - 1, y), at(x - 1, y - 1), at(x, y - 1)]
        ring = [c for i, c in enumerate(around) if c != around[i - 1]]
        if len(set(ring)) >= 3:
            o = ring[0][1]                    # shift so the cycle is read from the first tile
            cycles.append(tuple((t, (u[0] - o[0], u[1] - o[1])) for t, u in ring))
    area = np.array([float(len(s)) for s in tiles])
    centroid = np.array([np.mean(s, axis=0) + 0.5 for s in tiles])
    return PeriodicGraph(name, np.diag([float(P), float(Q)]), centroid, area,
                         tuple(sorted(edges)), tuple(cycles))


def bridged(f, aisle: np.ndarray) -> np.ndarray:
    """Join the components of ``aisle`` one at a time: grow a breadth-first search from one
    component through storage cells and turn the interior of the first path that reaches another
    component into aisle."""
    aisle = aisle.copy()
    while True:
        start = int(np.flatnonzero(aisle)[0])
        comp, stack = {start}, [start]
        while stack:
            for d in f.nbrs[stack.pop()]:
                if aisle[d] and d not in comp:
                    comp.add(d)
                    stack.append(d)
        if len(comp) == aisle.sum():
            return aisle
        parent, frontier, hit = {c: None for c in comp}, list(comp), None
        while frontier and hit is None:
            nxt = []
            for c in frontier:
                for d in f.nbrs[c]:
                    if d not in parent:
                        parent[d] = c
                        if aisle[d]:
                            hit = d
                            break
                        nxt.append(d)
                if hit is not None:
                    break
            frontier = nxt
        if hit is None:
            return aisle
        c = parent[hit]
        while c not in comp:
            aisle[c] = True
            c = parent[c]


def basketweave_tiles(k: int) -> list[list[tuple[int, int]]]:
    """1×k bricks in k×k blocks, horizontal and vertical blocks in a checkerboard; period 2k×2k."""
    def block(bx: int, by: int, horizontal: bool):
        x0, y0 = bx * k, by * k
        return [[(x0 + i, y0 + r) if horizontal else (x0 + r, y0 + i) for i in range(k)]
                for r in range(k)]
    return [t for bx in (0, 1) for by in (0, 1) for t in block(bx, by, (bx + by) % 2 == 0)]


def basketweave(k: int) -> PeriodicGraph:
    return polyomino_tiling(f"basketweave 1×{k}", (2 * k, 2 * k), basketweave_tiles(k))


def basketweave_layout(k: int, n: int):
    """The basketweave layout of the 2026-12-17 note on the n×n torus of the 1×k basketweave: the first
    brick of every block is aisle (bottom brick of a horizontal block, left brick of a vertical
    one). Each such brick touches every brick of a neighbouring block, so this dominates; it forms
    n disjoint diagonal lines, joined by n − 1 single bridge bricks. Aisle share
    (4n² + n − 1) / (4kn²) → 1/k."""
    g = basketweave(k)
    f = g.torus(n)
    return f, bridged(f, np.array([(c % g.k) % k == 0 for c in range(f.n)]))


def comb_tiles(k: int) -> list[list[tuple[int, int]]]:
    """Rows of horizontal 1×k bars, each followed by two rows of vertical 1×k bricks; period
    k × (2k + 1)."""
    bar = [[(i, 0) for i in range(k)]]
    return bar + [[(i, y0 + j) for j in range(k)] for y0 in (1, k + 1) for i in range(k)]


def comb(k: int) -> PeriodicGraph:
    return polyomino_tiling(f"comb 1×{k}", (k, 2 * k + 1), comb_tiles(k))


def comb_layout(k: int, n: int):
    """The bars are aisle: each touches the k bricks above it and the k below, and every brick
    touches exactly one bar. Bar rows are joined by n − 1 bridges of two bricks each. Aisle share
    (n² + 2(n − 1)) / ((2k + 1) n²) → 1/(2k + 1)."""
    g = comb(k)
    f = g.torus(n)
    return f, bridged(f, np.array([c % g.k == 0 for c in range(f.n)]))
