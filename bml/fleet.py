"""Reference fleet kernel for Theorem W (`formal/lean/BML/FleetWait.lean`, `FleetZones.lean`).

A layout is any directed traffic-rule graph: cells and their permitted successor cells.
Robots carry goal cells and hop only to vacant successors that shorten their distance to the
goal (CLASSIC start-of-step vacancy), with oldest-first claims. Zones are the strongly
connected components; their condensation is acyclic, so every closed walk stays inside one
zone. The admission controller keeps every zone below its cap, the zone's internal girth.
It gates admissions and hops into another zone alike.

The Lean theorems are about any legal work-conserving step; this module is one scheduler that
satisfies them, used to check the certified deadline on concrete layouts.
"""
from __future__ import annotations

import random
from collections import deque
from dataclasses import dataclass, field
from functools import cached_property, lru_cache
from typing import Hashable

Cell = Hashable


@dataclass(frozen=True, eq=False)  # identity hash: layouts are cache keys
class Layout:
    succ: dict  # cell -> tuple of permitted successor cells

    @cached_property
    def cells(self) -> tuple:
        return tuple(self.succ)

    @cached_property
    def pred(self) -> dict:
        p = {c: [] for c in self.succ}
        for u, vs in self.succ.items():
            for v in vs:
                p[v].append(u)
        return p

    def dist_to(self, goal: Cell) -> dict:
        """Distances to `goal` along permitted arcs (BFS on reversed arcs)."""
        return _dist_to(self, goal)

    @cached_property
    def zone(self) -> dict:
        """Strongly connected components (Tarjan), numbered in reverse topological order."""
        index, low, stack, on, comp, n = {}, {}, [], set(), {}, [0]
        count = [0]

        def visit(v):
            index[v] = low[v] = n[0]; n[0] += 1
            stack.append(v); on.add(v)
            for w in self.succ[v]:
                if w not in index:
                    visit(w); low[v] = min(low[v], low[w])
                elif w in on:
                    low[v] = min(low[v], index[w])
            if low[v] == index[v]:
                while True:
                    w = stack.pop(); on.discard(w); comp[w] = count[0]
                    if w == v:
                        break
                count[0] += 1

        for v in self.cells:
            if v not in index:
                visit(v)
        return comp

    def level(self, z: int) -> int:
        """Tarjan numbers sinks first; reversing gives a rank climbing along cross arcs."""
        return max(self.zone.values()) - z

    @cached_property
    def cap(self) -> dict:
        """Zone cap: the shortest closed walk inside the zone (∞ for an acyclic zone)."""
        big = len(self.cells) + 1
        out = {z: big for z in set(self.zone.values())}
        for u in self.cells:
            z = self.zone[u]
            seen, frontier = {u: 0}, deque([u])
            while frontier:
                v = frontier.popleft()
                for w in self.succ[v]:
                    if self.zone[w] != z:
                        continue
                    if w == u:
                        out[z] = min(out[z], seen[v] + 1)
                    elif w not in seen:
                        seen[w] = seen[v] + 1
                        frontier.append(w)
        return out


@lru_cache(maxsize=None)
def _dist_to(layout: Layout, goal: Cell) -> dict:
    d, frontier = {goal: 0}, deque([goal])
    while frontier:
        v = frontier.popleft()
        for u in layout.pred[v]:
            if u not in d:
                d[u] = d[v] + 1
                frontier.append(u)
    return d



def torus(w: int, h: int) -> Layout:
    """BML's one-way torus: east and north arcs; one zone of girth min(W, H)."""
    return Layout({(x, y): (((x + 1) % w, y), (x, (y + 1) % h)) for x in range(w) for y in range(h)})


def chained_loops(lengths: list[int], feeder: int = 3) -> Layout:
    """A feeder lane into one-way loops in series, each loop exiting into the next, then an
    outbound lane. Every loop is its own zone, so the caps add up."""
    succ, prev = {}, None
    for i in range(feeder):
        succ[("in", i)] = ()
        if prev is not None:
            succ[prev] = (("in", i),)
        prev = ("in", i)
    for k, n in enumerate(lengths):
        ring = [("loop", k, i) for i in range(n)]
        for i, c in enumerate(ring):
            succ[c] = (ring[(i + 1) % n],)
        succ[prev] = succ.get(prev, ()) + (ring[0],)
        prev = ring[n // 2]
    for i in range(feeder):
        succ[("out", i)] = ()
        succ[prev] = succ[prev] + (("out", i),)
        prev = ("out", i)
    return Layout(succ)


def two_way_grid(w: int, h: int) -> Layout:
    """Every aisle two-way: one zone of girth 2, so the goal-independent cap is one robot."""
    succ = {}
    for x in range(w):
        for y in range(h):
            succ[(x, y)] = tuple((x + dx, y + dy) for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1))
                                 if 0 <= x + dx < w and 0 <= y + dy < h)
    return Layout(succ)


@dataclass
class Fleet:
    layout: Layout
    pos: dict = field(default_factory=dict)
    goal: dict = field(default_factory=dict)
    age: dict = field(default_factory=dict)

    def dist(self, r: int) -> int:
        return self.layout.dist_to(self.goal[r])[self.pos[r]]

    def potential(self) -> int:
        return sum(self.dist(r) + 1 for r in self.pos)

    def zone_pop(self) -> dict:
        pop = {z: 0 for z in self.layout.cap}
        for c in self.pos.values():
            pop[self.layout.zone[c]] += 1
        return pop

    def capped(self) -> bool:
        return all(n < self.layout.cap[z] for z, n in self.zone_pop().items())

    def step(self, arrivals=()) -> tuple[set, int]:
        """One step; returns (robots that hopped or exited, number admitted)."""
        L, zone = self.layout, self.layout.zone
        occupied = set(self.pos.values())
        claimed, new_pos, moved = set(), {}, set()
        proj = self.zone_pop()  # an upper bound on each zone's population after the step

        def room(target, source=None) -> bool:
            z = zone[target]
            return (source is not None and zone[source] == z) or proj[z] + 1 < L.cap[z]

        for r in sorted(self.pos, key=lambda r: (-self.age[r], r)):
            here, d = self.pos[r], L.dist_to(self.goal[r])
            if d[here] == 0:
                moved.add(r)
                continue
            target = next((v for v in L.succ[here] if d.get(v, 1 << 60) < d[here]
                           and v not in occupied and v not in claimed and room(v, here)), None)
            if target is None:
                new_pos[r] = here
                continue
            claimed.add(target)
            if zone[target] != zone[here]:
                proj[zone[target]] += 1
            new_pos[r] = target
            moved.add(r)
        admitted = 0
        for r, cell, goal in arrivals:
            if cell in occupied or cell in claimed or not room(cell):
                continue
            claimed.add(cell)
            proj[zone[cell]] += 1
            new_pos[r], self.goal[r], self.age[r] = cell, goal, 0
            admitted += 1
        self.age = {r: (0 if r in moved or r not in self.pos else self.age[r] + 1) for r in new_pos}
        self.pos = new_pos
        self.goal = {r: self.goal[r] for r in new_pos}
        return moved, admitted


def fleet_bound(potential: int, dist: int, d_max: int, quota: int) -> int:
    """`fleetBound` of Lean: waitBound 1 Φ (dist+1) (D+1) quota."""
    return potential - (dist + 1) + (d_max + 2) * quota + 1


def random_run(layout: Layout, steps: int, arrival_rate: float, seed: int, initial: int = 10**9):
    """Yield (t, (pos, dist, Φ), moved, admitted) along a gated random run. Goals are drawn
    among cells reachable from the robot's start, so every distance is finite."""
    rng = random.Random(seed)
    cells = list(layout.cells)
    fleet = Fleet(layout)

    def reachable_goal(c):
        return rng.choice([g for g in cells if c in layout.dist_to(g)])

    for c in rng.sample(cells, len(cells)):
        if len(fleet.pos) >= initial:
            break
        z = layout.zone[c]
        if fleet.zone_pop()[z] + 1 < layout.cap[z]:
            r = len(fleet.pos)
            fleet.pos[r], fleet.goal[r], fleet.age[r] = c, reachable_goal(c), 0
    nxt, history = len(fleet.pos), []
    for t in range(steps):
        arrivals = []
        if rng.random() < arrival_rate:
            c = rng.choice(cells)
            arrivals.append((nxt, c, reachable_goal(c)))
            nxt += 1
        snapshot = (dict(fleet.pos), {r: fleet.dist(r) for r in fleet.pos}, fleet.potential())
        moved, admitted = fleet.step(arrivals)
        history.append((t, snapshot, moved, admitted, fleet.capped()))
    return history
