"""Reference fleet kernel for Theorem W (`formal/lean/BML/FleetWait.lean`).

Robots on a one-way W×H torus grid (east and north arcs, as in BML) carry goal cells. Each
step uses CLASSIC start-of-step vacancy and oldest-first claim resolution: robots are
processed by decreasing age; each exits at its goal, or takes its first vacant descending
option not yet claimed. Admissions are gated so the population stays below the girth.

The Lean theorem is about any legal work-conserving step; this module is one scheduler
that satisfies it, used to check the certified deadline on concrete runs.
"""
from __future__ import annotations

import random
from dataclasses import dataclass, field

Cell = tuple[int, int]


def torus_dist(w: int, h: int, a: Cell, b: Cell) -> int:
    """Directed distance on the one-way torus: east steps then north steps."""
    return (b[0] - a[0]) % w + (b[1] - a[1]) % h


def girth(w: int, h: int) -> int:
    """Shortest closed walk aW + bH with a + b ≥ 1 steps: min(W, H)."""
    return min(w, h)


def descending(w: int, h: int, c: Cell, goal: Cell) -> list[Cell]:
    d = torus_dist(w, h, c, goal)
    nbrs = [((c[0] + 1) % w, c[1]), (c[0], (c[1] + 1) % h)]
    return [n for n in nbrs if torus_dist(w, h, n, goal) < d]


@dataclass
class Fleet:
    w: int
    h: int
    pos: dict[int, Cell] = field(default_factory=dict)
    goal: dict[int, Cell] = field(default_factory=dict)
    age: dict[int, int] = field(default_factory=dict)

    def dist(self, r: int) -> int:
        return torus_dist(self.w, self.h, self.pos[r], self.goal[r])

    def potential(self) -> int:
        return sum(self.dist(r) + 1 for r in self.pos)

    def step(self, arrivals: list[tuple[int, Cell, Cell]] = ()) -> tuple[set[int], int]:
        """One step; returns (robots that hopped or exited, number admitted)."""
        occupied = set(self.pos.values())
        claimed: set[Cell] = set()
        new_pos, moved = {}, set()
        for r in sorted(self.pos, key=lambda r: (-self.age[r], r)):
            if self.dist(r) == 0:
                moved.add(r)
                continue
            target = next((n for n in descending(self.w, self.h, self.pos[r], self.goal[r])
                           if n not in occupied and n not in claimed), None)
            if target is None:
                new_pos[r] = self.pos[r]
            else:
                claimed.add(target)
                new_pos[r] = target
                moved.add(r)
        admitted = 0
        for r, cell, goal in arrivals:
            if cell in occupied or cell in claimed or len(self.pos) + admitted + 1 >= girth(self.w, self.h):
                continue
            claimed.add(cell)
            new_pos[r], self.goal[r], self.age[r] = cell, goal, 0
            admitted += 1
        self.age = {r: (0 if r in moved or r not in self.pos else self.age[r] + 1)
                    for r in new_pos}
        self.pos = new_pos
        self.goal = {r: self.goal[r] for r in new_pos}
        return moved, admitted


def fleet_bound(potential: int, dist: int, d_max: int, quota: int) -> int:
    """`fleetBound` of Lean: waitBound 1 Φ (dist+1) (D+1) quota."""
    return potential - (dist + 1) + (d_max + 2) * quota + 1


def random_run(w: int, h: int, robots: int, steps: int, arrival_rate: float, seed: int):
    """Yield (t, fleet snapshot before step, moved, admitted) along a gated random run."""
    rng = random.Random(seed)
    cells = [(x, y) for x in range(w) for y in range(h)]
    fleet = Fleet(w, h)
    for r, c in enumerate(rng.sample(cells, min(robots, girth(w, h) - 1))):
        fleet.pos[r], fleet.goal[r], fleet.age[r] = c, rng.choice(cells), 0
    nxt = len(fleet.pos)
    history = []
    for t in range(steps):
        arrivals = []
        if rng.random() < arrival_rate:
            arrivals.append((nxt, rng.choice(cells), rng.choice(cells)))
            nxt += 1
        snapshot = (dict(fleet.pos), {r: fleet.dist(r) for r in fleet.pos}, fleet.potential())
        moved, admitted = fleet.step(arrivals)
        history.append((t, snapshot, moved, admitted))
    return history
