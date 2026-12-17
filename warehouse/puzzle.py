"""Puzzle-based storage: a floor with no aisles (a simulation model, not a theorem).

Every cell of a W × H grid is a conveyor module that holds at most one bin; ``escorts`` cells are
empty. In one tick every module may pass its bin to a side neighbour, provided the moves are
consistent: no cell receives two bins and no bin moves into a cell that is not vacated this tick.
A retrieval brings a requested bin to a port cell on the left or right edge, where it is picked
and stays (it is returned at the port, so popular bins drift towards the ports by themselves).

Two movement rules:

- ``chain=True`` (decentralised conveyors, as in GridStore): the bins along a path from an escort
  to the cell a target needs all shift one step at once, so the escort reaches that cell in one
  tick;
- ``chain=False`` (one bin per path per tick): the escort moves one cell per tick.

Each port has up to ``inflight`` retrievals under way at once (the analogue of a robot fleet: 8 ports
× 8 in flight is 64 bins moving towards ports). A target steps along a shortest grid path to its port;
when its next cell is full, the nearest free escort is brought there along a path that avoids every
target and every cell already claimed this tick.
"""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass

import numpy as np

from warehouse.picking import ABC


@dataclass(frozen=True)
class Grid:
    W: int
    H: int
    ports: tuple[int, ...]

    @property
    def n(self) -> int:
        return self.W * self.H

    def xy(self, c: int) -> tuple[int, int]:
        return c % self.W, c // self.W

    def nbrs(self, c: int) -> list[int]:
        x, y = c % self.W, c // self.W
        out = []
        if x > 0:
            out.append(c - 1)
        if x < self.W - 1:
            out.append(c + 1)
        if y > 0:
            out.append(c - self.W)
        if y < self.H - 1:
            out.append(c + self.W)
        return out

    def toward(self, c: int, goal: int) -> list[int]:
        """Side neighbours of c one step closer to goal (Manhattan)."""
        (x, y), (gx, gy) = self.xy(c), self.xy(goal)
        out = []
        if gx != x:
            out.append(c + (1 if gx > x else -1))
        if gy != y:
            out.append(c + (self.W if gy > y else -self.W))
        return out


def grid(W: int = 40, H: int = 40, ports: int = 8) -> Grid:
    """Ports spread down the left and right edges, as on the aisle floors."""
    per = [ports // 2 + (i < ports % 2) for i in range(2)]
    cells = [round((i + 0.5) * H / k) * W + x for x, k in zip((0, W - 1), per) for i in range(k)]
    return Grid(W, H, tuple(cells))


def _escort_path(g: Grid, start: int, empty: np.ndarray, blocked: set[int]) -> list[int] | None:
    """Shortest path start, c1, …, e from ``start`` to the nearest empty cell e, avoiding ``blocked``
    (start itself must not be blocked)."""
    back = {start: -1}
    queue = deque([start])
    while queue:
        u = queue.popleft()
        if empty[u] and u != start:
            path = [u]
            while back[path[-1]] != -1:
                path.append(back[path[-1]])
            return path[::-1]
        for v in g.nbrs(u):
            if v not in back and v not in blocked:
                back[v] = u
                queue.append(v)
    return None


def simulate_puzzle(g: Grid, escorts: int, ticks: int = 3000, warmup: int = 500, seed: int = 0,
                    chain: bool = True, inflight: int = 1, abc=ABC, record: int = 0) -> dict:
    """Retrievals per 1000 ticks after ``warmup``. Bins are placed at random; demand follows ``abc``
    over bins. Returns throughput, mean retrieval time, moves per retrieval and optional frames
    (cell of every bin, or −1, per recorded tick)."""
    rng = np.random.default_rng(seed)
    cells = rng.permutation(g.n)
    holes = set(cells[:escorts].tolist())
    holes -= set(g.ports)                       # ports start full, so the escorts are elsewhere
    while len(holes) < escorts:
        holes.add(int(cells[len(holes) + len(g.ports)]))
    at = np.full(g.n, -1)                       # bin id in each cell, −1 if empty
    bins = [c for c in range(g.n) if c not in holes]
    for b, c in enumerate(bins):
        at[c] = b
    where = np.array(bins)                       # cell of each bin
    nb = len(bins)
    counts = np.diff(np.round(np.cumsum([0] + [s for s, _ in abc]) * nb).astype(int))
    cls = rng.permutation(np.repeat(np.arange(len(abc)), counts))
    members = [np.flatnonzero(cls == k) for k in range(len(abc))]
    share = np.array([p for _, p in abc])

    def draw(busy):
        while True:
            m = members[rng.choice(len(share), p=share)]
            b = int(m[rng.integers(len(m))])
            if b not in busy:
                return b

    jobs: list[tuple[int, int, int]] = []       # (port, bin, start tick)
    done, times, moves, frames = 0, [], 0, []
    dist = lambda c, p: abs(c % g.W - p % g.W) + abs(c // g.W - p // g.W)
    for t in range(ticks):
        busy = {b for _, b, _ in jobs}
        for p in g.ports:                        # every port keeps ``inflight`` bins coming
            for _ in range(inflight - sum(q == p for q, _, _ in jobs)):
                b = draw(busy)
                busy.add(b)
                jobs.append((p, b, t))
        arrived = [j for j in jobs if where[j[1]] == j[0]]
        for p, b, t0 in arrived:                 # picked, and returned at the port
            jobs.remove((p, b, t0))
            if t >= warmup:
                done += 1
                times.append(t - t0)
        empty = at < 0
        targets = {int(where[b]) for _, b, _ in jobs}
        claimed: set[int] = set()
        shifts: list[tuple[int, int]] = []       # (from, to) bin moves this tick
        for p, b, t0 in sorted(jobs, key=lambda j: dist(int(where[j[1]]), j[0])):   # nearest first
            c = int(where[b])
            if c in claimed:
                continue
            steps = [v for v in g.toward(c, p) if v not in claimed]
            free = [v for v in steps if empty[v]]
            if free:
                shifts.append((c, free[0]))
                claimed |= {c, free[0]}
                continue
            best = None
            for v in steps:
                path = _escort_path(g, v, empty, (targets - {v}) | claimed | {c})
                if path and (best is None or len(path) < len(best)):
                    best = path
            if best is None:
                continue
            if chain:                            # every bin on the path shifts towards the escort
                moved = list(zip(best[:-1], best[1:]))
            else:                                # only the bin next to the escort moves
                moved = [(best[-2], best[-1])]
            shifts += moved
            claimed |= set(best) | {c}
        # Apply all shifts at once: read sources first, then write.
        moving = [(u, v, int(at[u])) for u, v in shifts]
        for u, _, _ in moving:
            at[u] = -1
        for _, v, b in moving:
            assert at[v] < 0, "two bins in one cell"
            at[v] = b
            where[b] = v
        if t >= warmup:
            moves += len(moving)
        if record and t >= ticks - record:
            frames.append(where.copy())
    span = ticks - warmup
    return {"throughput": 1000 * done / span, "time": float(np.mean(times)) if times else float("inf"),
            "moves_per_pick": moves / max(done, 1), "bins": nb, "frames": frames}
