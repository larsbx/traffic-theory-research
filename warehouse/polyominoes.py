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
    """Join the components of ``aisle`` by turning single storage cells that touch two of them
    into aisle, one per merge (so components − 1 cells), until connected or stuck."""
    aisle = aisle.copy()
    while True:
        comp = -np.ones(f.n, int)
        for c0 in np.flatnonzero(aisle):
            if comp[c0] < 0:
                stack, comp[c0] = [c0], c0
                while stack:
                    for d in f.nbrs[stack.pop()]:
                        if aisle[d] and comp[d] < 0:
                            comp[d] = c0
                            stack.append(d)
        bridge = next((c for c in np.flatnonzero(~aisle)
                       if len({comp[d] for d in f.nbrs[c] if aisle[d]}) >= 2), None)
        if bridge is None:
            return aisle
        aisle[bridge] = True


def basketweave(k: int) -> PeriodicGraph:
    """1×k bricks in k×k blocks, horizontal and vertical blocks in a checkerboard."""
    def block(bx: int, by: int, horizontal: bool):
        x0, y0 = bx * k, by * k
        return [[(x0 + i, y0 + r) if horizontal else (x0 + r, y0 + i) for i in range(k)]
                for r in range(k)]
    tiles = [t for bx in (0, 1) for by in (0, 1) for t in block(bx, by, (bx + by) % 2 == 0)]
    return polyomino_tiling(f"basketweave 1×{k}", (2 * k, 2 * k), tiles)


def basketweave_layout(k: int, n: int):
    """The layout of Theorem E's sharpness half on the n×n torus of the 1×k basketweave: the first
    brick of every block is aisle (bottom brick of a horizontal block, left brick of a vertical
    one). Each such brick touches every brick of a neighbouring block, so this dominates; it forms
    n disjoint diagonal lines, joined by n − 1 single bridge bricks. Aisle share
    (4n² + n − 1) / (4kn²) → 1/k."""
    g = basketweave(k)
    f = g.torus(n)
    return f, bridged(f, np.array([(c % g.k) % k == 0 for c in range(f.n)]))
