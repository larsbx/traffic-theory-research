"""Floors made of square, hexagonal or triangular cells, all of area 1.

A floor is the W×H patch of one of three lattices, with cells indexed ``c = y*W + x``:

- ``square``: 4 neighbours, centres on the unit grid;
- ``hex``: hexagonal cells in odd-r offset rows, 6 neighbours (a triangular lattice of centres);
- ``tri``: triangular cells, up-pointing when ``x + y`` is even, 3 neighbours (a honeycomb of centres).

Positions put the cell centres in the plane with every cell of area 1, so distances on different
floors compare like for like. A torus floor wraps both coordinates (W and H must be even for
``hex`` and ``tri``).
"""
from __future__ import annotations

from functools import cached_property
from math import sqrt

import numpy as np

LATTICES = ("square", "hex", "tri")

HEX_SPACING = sqrt(2 / sqrt(3))      # centre spacing of unit-area hexagons
TRI_SIDE = 2 / 3 ** 0.25             # side of a unit-area triangle


def _offsets(name: str, x: int, y: int) -> list[tuple[int, int]]:
    if name == "square":
        return [(x - 1, y), (x + 1, y), (x, y - 1), (x, y + 1)]
    if name == "hex":
        dx = y % 2                    # odd rows are shifted half a cell to the right
        return [(x - 1, y), (x + 1, y), (x - 1 + dx, y - 1), (x + dx, y - 1),
                (x - 1 + dx, y + 1), (x + dx, y + 1)]
    if name == "tri":
        up = (x + y) % 2 == 0
        return [(x - 1, y), (x + 1, y), (x, y - 1) if up else (x, y + 1)]
    raise ValueError(name)


class Floor:
    def __init__(self, name: str, w: int, h: int, torus: bool = False):
        if torus and name != "square":
            assert w % 2 == 0 and h % 2 == 0, "hex and tri tori need even sides"
        self.name, self.w, self.h, self.torus = name, w, h, torus
        self.n = w * h
        self.nbrs: list[list[int]] = []
        for y in range(h):
            for x in range(w):
                cells = []
                for u, v in _offsets(name, x, y):
                    if torus:
                        cells.append((v % h) * w + u % w)
                    elif 0 <= u < w and 0 <= v < h:
                        cells.append(v * w + u)
                self.nbrs.append(cells)
        self.nbr_sets = [frozenset(c) for c in self.nbrs]

    def index(self, x: int, y: int) -> int:
        return y * self.w + x

    def coords(self, c: int) -> tuple[int, int]:
        return c % self.w, c // self.w

    def centre(self) -> int:
        return self.index(self.w // 2, self.h // 2)

    @cached_property
    def pos(self) -> np.ndarray:
        x, y = np.meshgrid(np.arange(self.w), np.arange(self.h))
        x, y = x.ravel().astype(float), y.ravel().astype(float)
        if self.name == "square":
            return np.stack([x, y], axis=1)
        if self.name == "hex":
            return HEX_SPACING * np.stack([x + 0.5 * (y % 2), y * sqrt(3) / 2], axis=1)
        height = TRI_SIDE * sqrt(3) / 2
        up = (x + y) % 2 == 0
        return np.stack([(x + 1) * TRI_SIDE / 2, y * height + np.where(up, height / 3, 2 * height / 3)], axis=1)

    @cached_property
    def step(self) -> float:
        """Distance between the centres of adjacent cells."""
        c = self.centre()
        return float(np.linalg.norm(self.pos[self.nbrs[c][0]] - self.pos[c]))

    # Lattice constants, read off a torus so that boundaries do not interfere.
    @cached_property
    def _torus(self) -> "Floor":
        return self if self.torus else Floor(self.name, 6, 6, torus=True)

    @property
    def degree(self) -> int:
        return len(self._torus.nbrs[0])

    @property
    def common(self) -> int:
        """Common neighbours of two adjacent cells (the same for every pair on these lattices)."""
        t = self._torus
        return min(len(t.nbr_sets[c] & t.nbr_sets[d]) for c in range(t.n) for d in t.nbrs[c])

    @property
    def branching(self) -> int:
        """k = Δ − 2 − t: storage cells an aisle cell can add beyond its predecessor's reach (W1)."""
        return self.degree - 2 - self.common
