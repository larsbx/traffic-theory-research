"""The 11 Archimedean tilings and their 11 Laves duals as periodic floors.

An Archimedean tiling is given by its vertex set modulo a lattice (edge length 1). Everything else
is derived: edges join vertices at distance 1, faces are traced from the rotation system (turn as
far left as possible), a face's neighbours are the faces across its edges. The Laves dual swaps the
roles: its cells are the vertices, adjacent along edges, each cell being the polygon through the
centroids of the faces around its vertex.

The result is a *periodic graph*: base cells with areas and centroids, and edges ``(i, j, o)``
meaning cell i in lattice cell 0 touches cell j in lattice cell o. ``PeriodicGraph.torus(n, m)``
unrolls it on an n×m torus with the ``Floor`` interface (``n``, ``nbrs``, ``pos``, ``torus``) plus
per-cell ``area``, so ``warehouse.layout`` and ``warehouse.optimize`` apply unchanged.
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import cached_property
from functools import reduce
from itertools import combinations
from math import atan2, cos, gcd, pi, radians, sin, sqrt

import numpy as np

EPS = 1e-6
Vec = tuple[float, float]
Off = tuple[int, int]


def _shoelace(pts: np.ndarray) -> tuple[float, np.ndarray]:
    x, y = pts[:, 0], pts[:, 1]
    xn, yn = np.roll(x, -1), np.roll(y, -1)
    cross = x * yn - xn * y
    a = cross.sum() / 2
    return a, np.array([((x + xn) * cross).sum(), ((y + yn) * cross).sum()]) / (6 * a)


@dataclass(frozen=True)
class PeriodicGraph:
    name: str
    lattice: np.ndarray            # rows a, b
    centroid: np.ndarray           # base cell centroids, shape (k, 2)
    area: np.ndarray               # base cell areas
    edges: tuple[tuple[int, int, Off], ...]
    cycles: tuple[tuple[tuple[int, Off], ...], ...] = ()   # cells around each tiling vertex, in order

    @property
    def k(self) -> int:
        return len(self.area)

    def degrees(self) -> list[int]:
        return [sum(1 for i, _, _ in self.edges if i == c) for c in range(self.k)]

    def torus(self, n: int, m: int | None = None) -> "TorusFloor":
        return TorusFloor(self, n, n if m is None else m)


class TorusFloor:
    """An n×m torus of lattice cells (n along a, m along b), with the ``Floor`` interface used by
    layout/optimize, per-cell ``area``, and ``links``: each neighbour with the lattice step to it."""

    torus = True

    def __init__(self, g: PeriodicGraph, n: int, m: int):
        self.g, self.sides = g, (n, m)
        self.n = g.k * n * m
        idx = lambda c, u, v: ((u % n) * m + v % m) * g.k + c
        self.links: list[set[tuple[int, Off]]] = [set() for _ in range(self.n)]
        for u in range(n):
            for v in range(m):
                for i, j, o in g.edges:
                    self.links[idx(i, u, v)].add((idx(j, u + o[0], v + o[1]), o))
        self.nbrs = [sorted({d for d, _ in ls}) for ls in self.links]
        self.nbr_sets = [frozenset(s) for s in self.nbrs]
        uv = np.array([(u, v) for u in range(n) for v in range(m) for _ in range(g.k)])
        self.pos = g.centroid[np.tile(np.arange(g.k), n * m)] + uv @ g.lattice
        self.area = np.tile(g.area, n * m)

    def windings(self, aisle: np.ndarray) -> list[Off] | None:
        """Windings (in torus periods) of cycles generating the aisle's cycle space, or None if
        the aisle cells are disconnected on the torus."""
        cells = np.flatnonzero(aisle)
        disp = {int(cells[0]): (0, 0)}
        queue, found = [int(cells[0])], []
        while queue:
            c = queue.pop()
            for d, o in self.links[c]:
                if aisle[d]:
                    to = (disp[c][0] + o[0], disp[c][1] + o[1])
                    if d not in disp:
                        disp[d] = to
                        queue.append(d)
                    elif to != disp[d]:
                        found.append(tuple((to[i] - disp[d][i]) // self.sides[i] for i in (0, 1)))
        return found if len(disp) == len(cells) else None

    def winds(self, aisle: np.ndarray, axis: int) -> bool:
        """Some closed aisle walk winds exactly once along ``axis`` (connected aisles assumed)."""
        w = self.windings(aisle)
        return w is not None and reduce(gcd, (x[axis] for x in w), 0) == 1

    def lifts_connected(self, aisle: np.ndarray) -> bool:
        """The periodic repetition of the aisle cells is connected: windings generate ℤ²."""
        w = self.windings(aisle)
        return w is not None and reduce(gcd, (a * d - b * c for (a, b), (c, d) in combinations(w, 2)), 0) == 1

    def delta(self, c: int, d: int) -> np.ndarray:
        """Shortest torus displacement from cell c to cell d."""
        period = np.array(self.sides)[:, None] * self.g.lattice
        raw = self.pos[d] - self.pos[c]
        shifts = np.array([(s, t) for s in (-1, 0, 1) for t in (-1, 0, 1)]) @ period
        cand = raw + shifts
        return cand[np.argmin((cand ** 2).sum(axis=1))]


# --- Archimedean tilings from their vertex sets -------------------------------------------

def _reduce(lattice: np.ndarray, pts: list[Vec]) -> np.ndarray:
    inv = np.linalg.inv(lattice)
    frac = np.asarray(pts) @ inv
    frac -= np.floor(frac + EPS)
    keep: list[np.ndarray] = []
    for f in frac:
        if not any(np.allclose((f - g + 0.5) % 1 - 0.5, 0, atol=1e-6) for g in keep):
            keep.append(f)
    return np.array(keep) @ lattice


def _polygons(lattice, centres, sides, radius, phase) -> np.ndarray:
    """Vertices of regular polygons at the given centres (degrees for ``phase``)."""
    pts = [(cx + radius * cos(radians(phase + 360 * m / sides)),
            cy + radius * sin(radians(phase + 360 * m / sides)))
           for cx, cy in centres for m in range(sides)]
    return _reduce(lattice, pts)


@dataclass(frozen=True)
class Tiling:
    """Vertex set modulo a lattice; derived edges and faces."""
    name: str
    lattice: np.ndarray
    verts: np.ndarray

    @cached_property
    def out(self) -> list[list[tuple[int, Off, np.ndarray]]]:
        """Unit edges out of each base vertex, counter-clockwise: (target, offset, vector)."""
        res = []
        for p in self.verts:
            es = [(j, (s, t), q + s * self.lattice[0] + t * self.lattice[1] - p)
                  for j, q in enumerate(self.verts) for s in range(-3, 4) for t in range(-3, 4)]
            es = [e for e in es if abs(np.linalg.norm(e[2]) - 1) < 1e-6]
            res.append(sorted(es, key=lambda e: atan2(e[2][1], e[2][0])))
        return res

    @cached_property
    def faces(self) -> tuple[list[dict], dict]:
        """Faces traced with the interior on the left. Returns the faces (polygon relative to the
        start vertex) and, per directed edge (u, slot), the face on its left and that face's
        lattice shift when the edge's tail sits in lattice cell 0."""
        owner: dict[tuple[int, int], tuple[int, Off]] = {}
        faces: list[dict] = []
        for u0 in range(len(self.verts)):
            for s0 in range(len(self.out[u0])):
                if (u0, s0) in owner:
                    continue
                u, s, off, pts = u0, s0, (0, 0), []
                walk = []
                while True:
                    walk.append(((u, s), off))
                    pts.append(self.verts[u] + off[0] * self.lattice[0] + off[1] * self.lattice[1])
                    v, o, vec = self.out[u][s]
                    off = (off[0] + o[0], off[1] + o[1])
                    back = next(r for r, e in enumerate(self.out[v]) if np.allclose(e[2], -vec))
                    u, s = v, (back - 1) % len(self.out[v])     # next edge clockwise of the way back
                    if (u, s) == (u0, s0):
                        assert off == (0, 0), "face does not close"
                        break
                f = len(faces)
                area, cen = _shoelace(np.array(pts))
                assert area > 0
                faces.append({"sides": len(pts), "area": area, "centroid": cen,
                              "walk": tuple((key[0], o) for key, o in walk)})
                for key, o in walk:
                    owner[key] = (f, (-o[0], -o[1]))
        return faces, owner

    def config(self, u: int) -> tuple[int, ...]:
        faces, owner = self.faces
        return tuple(faces[owner[u, s][0]]["sides"] for s in range(len(self.out[u])))

    def tiles(self) -> PeriodicGraph:
        faces, owner = self.faces
        edges = set()
        for (u, s), (f, sh) in owner.items():
            v, o, vec = self.out[u][s]
            back = next(r for r, e in enumerate(self.out[v]) if np.allclose(e[2], -vec))
            g, sh2 = owner[v, back]
            # the face across edge (u→v) is face g shifted by sh2 + o; ours is f shifted by sh
            edges.add((f, g, (sh2[0] + o[0] - sh[0], sh2[1] + o[1] - sh[1])))
        cen = np.array([fc["centroid"] for fc in faces])
        cycles = tuple(tuple(owner[u, s] for s in range(len(outs))) for u, outs in enumerate(self.out))
        return PeriodicGraph(self.name, self.lattice, cen,
                             np.array([fc["area"] for fc in faces]), tuple(sorted(edges)), cycles)

    def dual(self) -> PeriodicGraph:
        faces, owner = self.faces
        cens, areas, edges = [], [], set()
        for u, outs in enumerate(self.out):
            pts = np.array([faces[owner[u, s][0]]["centroid"] + owner[u, s][1] @ self.lattice
                            for s in range(len(outs))])
            a, c = _shoelace(pts)
            cens.append(c)
            areas.append(a)
            edges |= {(u, v, o) for v, o, _ in outs}
        return PeriodicGraph(f"dual {self.name}", self.lattice, np.array(cens), np.array(areas),
                             tuple(sorted(edges)), tuple(fc["walk"] for fc in faces))


def _tri(d: float) -> np.ndarray:
    return d * np.array([[1, 0], [0.5, sqrt(3) / 2]])


def _sq(d: float) -> np.ndarray:
    return d * np.eye(2)


def archimedean() -> dict[str, Tiling]:
    r = lambda m: 1 / (2 * sin(pi / m))             # circumradius of a unit-edge regular m-gon
    s3, s2 = sqrt(3), sqrt(2)
    T: dict[str, Tiling] = {}

    def poly(name, lattice, centres, m, phase):
        T[name] = Tiling(name, lattice, _polygons(lattice, centres, m, r(m), phase))

    def raw(name, lattice, pts):
        T[name] = Tiling(name, lattice, _reduce(lattice, pts))

    raw("3.3.3.3.3.3", _tri(1), [(0, 0)])
    poly("4.4.4.4", _sq(1), [(0, 0)], 4, 45)
    poly("6.6.6", _tri(s3), [(0, 0)], 6, 30)
    poly("3.6.3.6", _tri(2), [(0, 0)], 6, 0)
    poly("3.4.6.4", _tri(1 + s3), [(0, 0)], 6, 30)
    poly("4.8.8", _sq(1 + s2), [(0, 0)], 8, 22.5)
    poly("3.12.12", _tri(2 + s3), [(0, 0)], 12, 15)
    poly("4.6.12", _tri(3 + s3), [(0, 0)], 12, 15)
    raw("3.3.3.4.4", np.array([[1, 0], [0.5, 1 + s3 / 2]]), [(0, 0), (0, 1)])
    d = sqrt(2 + s3)
    lat = _sq(d)
    T["3.3.4.3.4"] = Tiling("3.3.4.3.4", lat, _reduce(lat, [
        p for (c, ph) in (((0, 0), 60), ((d / 2, d / 2), 30))
        for p in [(c[0] + r(4) * cos(radians(ph + 90 * m)), c[1] + r(4) * sin(radians(ph + 90 * m)))
                  for m in range(4)]]))
    a = np.array([2.5, s3 / 2])
    lat = np.array([a, [a[0] / 2 - a[1] * s3 / 2, a[0] * s3 / 2 + a[1] / 2]])
    poly("3.3.3.3.6", lat, [(0, 0)], 6, 0)
    return T


LAVES = {"3.3.3.3.3.3": "hexagonal", "4.4.4.4": "square", "6.6.6": "triangular",
         "3.6.3.6": "rhombille", "3.4.6.4": "deltoidal trihexagonal", "4.8.8": "tetrakis square",
         "3.12.12": "triakis triangular", "4.6.12": "kisrhombille",
         "3.3.3.4.4": "prismatic pentagonal", "3.3.4.3.4": "Cairo pentagonal",
         "3.3.3.3.6": "floret pentagonal"}


def canonical(cfg: tuple[int, ...]) -> tuple[int, ...]:
    """Least rotation or reflection of a vertex configuration."""
    rots = [cfg[i:] + cfg[:i] for i in range(len(cfg))]
    return min(rots + [tuple(reversed(x)) for x in rots])
