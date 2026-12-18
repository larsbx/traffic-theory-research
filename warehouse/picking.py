"""Robots picking on a bounded floor: storage capacity against throughput (a simulation, not a proof).

A floor is a set of *units* of area 1 (unit squares, or hexagons of area 1) grouped into *tiles*.
Aisle tiles carry robots, one robot per unit; storage tiles hold one bin per unit. A bin in a storage
tile is reached through a *face* unit of its tile (a unit touching an aisle unit); a bin at depth d
(1 + distance inside the tile to the nearest face) costs 2·handling·(d − 1) extra ticks, for moving
the bins in front of it out and back. The first column (and, on two-sided floors, the last) is a cross aisle holding the ports.

Demand follows an ABC curve: each bin holds one SKU, and ``ABC`` gives each class its share of
the SKUs and of the picks (by default 20% of SKUs draw 80% of picks, 30% draw 15%, 50% draw 5%).
*Slotting* assigns SKUs to bins. ``random`` shuffles them; ``abc`` ranks bins by access cost (round
trip from the nearest port plus digging) and gives the cheapest bins to class A, the next to B, the
rest to C. ``balanced`` does the same per port: each bin belongs to its nearest port, and the
ports are dealt bins in turn, so every port gets the same share of A items. A pick draws a class by its pick share, then a bin of that class uniformly.

With ``oneway``, the aisle rows between two cross aisles alternate east and west (robots may
not step along a row against its heading); the cross aisles stay two-way. With ``loop`` the cross
aisles are one-way too, left northbound and right southbound, so traffic circulates and no two
robots ever meet head-on in an aisle; the cross aisles are one-way only strictly between the bottom
westbound row and the top eastbound row, and two-way from those rows outwards, which keeps every aisle unit reachable
from every other.

With ``perimeter`` the loop runs round the whole floor: the top row becomes an
eastbound aisle, the bottom aisle row runs west, the left cross aisle runs north and the right one south
over their full height, and the bars between alternate. Every aisle unit is then one-way, so two
robots can meet head-on only between a bar and a bay beside it.

With ``bays`` = m (comb only), every m columns each aisle row gets a *passing bay*: ``bay_len``
(default 3) storage units directly above the bar become aisle, a short second lane beside it. A
robot can pass a busy one at any bar unit strictly inside the bay. Each costs one
bin; the lanes behind it are dug from the bay, one bin shallower. With ``detour``, a robot blocked
by a busy robot (digging or dropping) re-plans its route around that unit if the extra distance is
less than the busy robot's remaining time, and keeps the new route until it reaches its goal.

``hex_stack_grid`` is a different system: every hexagonal cell is a stack of ``stack`` bins and
robots drive on top of the stacks. Each line of cells along each of the three axes is one-way,
neighbouring lines alternate, and a one-way ring road runs round the edge, so every link between
neighbouring cells is one-way. The ports sit on the ring and hold no stack; a bin at depth d in its
stack (1 = top) costs 2·handling·(d − 1) ticks of digging, like a lane.

With ``lift`` = λ steps per bin height, a stack-grid robot's gripper takes 2λj steps to bring up the
bin at depth j. Digging out a bin at depth d lifts off the d − 1 bins above it and puts them back,
and lifts the bin itself: ``dig_time`` = 2·handling·(d − 1) + 2λd² in all (λ = 0 for lanes).

``fallback`` = n lets a robot blocked for n ticks take any free legal move (default 15); ``None``
turns that escape off. ``simulate_reserved`` replaces local rules by a reservation controller: before
leaving the port a robot books its whole trip in a space-time table (route to the bin, the cell
while it digs, route back to a port), avoiding every cell-tick and every swap already booked. Each
plan ends at a port, which holds any number of robots, so robots never meet and never gridlock.

A robot: leaves a port, drives to the aisle unit at the face of the chosen bin, picks (1 tick
plus digging), drives to the nearest port, drops (1 tick), repeats. Each tick a robot moves to a
neighbouring unit one step closer to its goal if that unit is free; two robots facing each other
swap at a cost of ``passing`` ticks each (default 2); a robot blocked for 15 ticks takes any free neighbour.
Ports hold any number of robots. Time is in units of one square step; hexagon steps are longer
(centre distance √(2/√3) ≈ 1.075 at area 1), which ``Floor.step`` scales.
"""
from __future__ import annotations

import heapq
from collections import Counter, deque
from dataclasses import dataclass
from functools import cached_property
from math import sqrt
from types import SimpleNamespace

import numpy as np

from warehouse.polyominoes import bridged


@dataclass(frozen=True)
class Floor:
    name: str
    nbrs: tuple[tuple[int, ...], ...]     # unit adjacency
    tile: tuple[int, ...]                  # unit -> tile
    aisle: np.ndarray                      # per unit
    pos: np.ndarray                        # unit centres, for drawing
    ports: tuple[int, ...]
    step: float = 1.0                      # length of one move
    heading: np.ndarray | None = None      # per unit: allowed direction (n×2), zero for two-way
    arcs: tuple[tuple[int, ...], ...] | None = None   # explicit one-way links (stack grids)
    stack: int = 0                         # bins per stack, if every non-port unit is a stack
    levels: int = 1                        # rack levels above every storage unit (aisle floors)
    ring_cells: frozenset = frozenset()

    @property
    def n(self) -> int:
        return len(self.nbrs)

    def can(self, u: int, v: int) -> bool:
        """A robot may step from aisle unit u to v: v is aisle, and the step does not run against
        the heading of a one-way row it leaves along or enters along."""
        if not self.aisle[v]:
            return False
        if self.heading is None:
            return True
        d = self.pos[v] - self.pos[u]
        return d @ self.heading[u] >= -1e-9 and d @ self.heading[v] >= -1e-9

    @cached_property
    def succ(self) -> tuple[tuple[int, ...], ...]:
        if self.arcs is not None:
            return self.arcs
        return tuple(tuple(v for v in self.nbrs[u] if self.can(u, v)) for u in range(self.n))

    @cached_property
    def pred(self) -> tuple[tuple[int, ...], ...]:
        out = [[] for _ in range(self.n)]
        for u, vs in enumerate(self.succ):
            if self.aisle[u]:
                for v in vs:
                    out[v].append(u)
        return tuple(map(tuple, out))

    def slots(self) -> list[tuple[int, int, int, int]]:
        """(bin, access unit, depth, climb) for every bin. Depth counts the bins to move aside plus
        one; climb counts the levels the gripper travels, each way. Digging a stack's bin at depth d
        lifts it and the d − 1 bins above it, about d² levels; a rack bin on level l (1 = floor)
        is the only one lifted, l levels, and digging along its lane happens on that level."""
        if self.stack:
            return [(b, a, d, d * d) for b, a, d in self.bins()]
        L = self.levels
        return [(b * L + l, a, d, l + 1) for b, a, d in self.bins() for l in range(L)]

    def bins(self) -> list[tuple[int, int, int]]:
        """(bin unit, access aisle unit, depth) for every storage unit; on a stack grid, (bin id, its
        cell, depth from the top) for every bin. Rack levels are in ``slots``."""
        if self.stack:
            ports = set(self.ports)
            return [(c * self.stack + j, c, j + 1) for c in range(self.n) if c not in ports for j in range(self.stack)]
        out = []
        members: dict[int, list[int]] = {}
        for u, t in enumerate(self.tile):
            if not self.aisle[u]:
                members.setdefault(t, []).append(u)
        for units in members.values():
            inside = set(units)
            faces = [u for u in units if any(self.aisle[v] for v in self.nbrs[u])]
            dist, near = {u: 0 for u in faces}, {u: u for u in faces}
            queue = deque(faces)
            while queue:
                u = queue.popleft()
                for v in self.nbrs[u]:
                    if v in inside and v not in dist:
                        dist[v], near[v] = dist[u] + 1, near[u]
                        queue.append(v)
            for u in units:
                f = near[u]
                out.append((u, min(v for v in self.nbrs[f] if self.aisle[v]), dist[u] + 1))
        return out


def _finish(name, nbrs, tile, aisle_tile, pos, ports, step=1.0, row=None, side=None, loop="") -> Floor:
    """Make undominated storage tiles aisle, then join the aisle tiles into one component (whole
    tiles become bridges), both at tile level."""
    ntiles = max(tile) + 1
    tn = [set() for _ in range(ntiles)]
    for u, vs in enumerate(nbrs):
        for v in vs:
            if tile[u] != tile[v]:
                tn[tile[u]].add(tile[v])
    tf = SimpleNamespace(n=ntiles, nbrs=[sorted(s) for s in tn])
    a = np.array([aisle_tile(t) for t in range(ntiles)])
    a |= np.array([not a[t] and not any(a[s] for s in tn[t]) for t in range(ntiles)])
    a = bridged(tf, a)
    aisle = a[list(tile)]
    head = None
    if row is not None:            # one-way rows (row(u) = ±1), and with ``loop`` one-way cross aisles
        n = len(tile)
        head = np.zeros((n, 2))
        rd = np.array([row(u) if aisle[u] else 0 for u in range(n)])
        head[:, 0] = rd
        if loop == "perimeter":
            for u in range(n):
                if aisle[u] and side(u):
                    head[u] = (0, 1) if side(u) == "L" else (0, -1)
        elif loop:
            ends = np.array([any(side(v) for v in nbrs[u]) for u in range(n)])   # rows meeting a cross aisle
            top_east = pos[(rd > 0) & ends][:, 1].max()
            bottom_west = pos[(rd < 0) & ends][:, 1].min()
            for u in range(n):
                if aisle[u] and side(u) and bottom_west + 1e-9 < pos[u][1] < top_east - 1e-9:
                    head[u] = (0, 1) if side(u) == "L" else (0, -1)
    return Floor(name, tuple(tuple(v) for v in nbrs), tuple(tile), aisle, pos, tuple(ports), step, head)


def _port_units(idx, W: int, H: int, ports: int, sides: int) -> list[int]:
    """``ports`` units spread evenly down the cross aisle(s): column 0, and column W − 1 if two sides."""
    cols = (0, W - 1)[:sides]
    per = [ports // sides + (i < ports % sides) for i in range(sides)]
    return [idx(c, round((i + 0.5) * H / n)) for c, n in zip(cols, per) for i in range(n)]


def square_floor(pattern: str, k: int, W: int = 40, H: int = 40, ports: int = 4, sides: int = 1,
                 cross: int = 1, oneway: str = "", bays: int = 0, bay_len: int = 3) -> Floor:
    """``comb`` (k = 1 is aisle rows with two storage rows on unit squares) or ``basketweave``, with a
    cross aisle ``cross`` units wide on the left (and on the right if ``sides`` = 2) holding the
    ports."""
    lo, hi = cross, W - cross if sides == 2 else W                       # interior columns
    def bay(x):                    # x lies in a whole window of ``bay_len`` columns centred in its block of ``bays``
        if not bays or not lo <= x < hi:
            return False
        r, start, first = (x - lo) % bays, x - (x - lo) % bays, (bays - bay_len) // 2
        return first <= r < first + bay_len and start + first + bay_len < hi      # clear of the cross aisle

    def key(x, y):
        if x < cross or (sides == 2 and x >= W - cross):
            return ("cross", x, y)                                        # cross aisle units
        if pattern == "comb":
            if oneway == "perimeter" and y == H - 1:
                return ("ring", x)                                        # the top edge of the loop
            r = y % (2 * k + 1)
            if r == 1 and bay(x):
                return ("bay", x, y)
            return ("bar", x // k, y // (2 * k + 1)) if r == 0 else ("brick", x, y // (2 * k + 1), (r - 1) // k)
        bx, by = x // k, y // k
        return ("h", bx, by, y % k) if (bx + by) % 2 == 0 else ("v", bx, by, x % k)

    keys = [key(x, y) for y in range(H) for x in range(W)]
    ids = {kk: i for i, kk in enumerate(dict.fromkeys(keys))}
    tile = [ids[kk] for kk in keys]
    first = {}
    for kk, t in ids.items():
        first[t] = kk
    def aisle_tile(t):
        kk = first[t]
        return kk[0] in ("cross", "bar", "bay", "ring") or (kk[0] == "h" and kk[3] == 0) or (kk[0] == "v" and kk[3] == 0)
    idx = lambda x, y: y * W + x
    nbrs = [[idx(x + dx, y + dy) for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1))
             if 0 <= x + dx < W and 0 <= y + dy < H] for y in range(H) for x in range(W)]
    pos = np.array([(x + 0.5, y + 0.5) for y in range(H) for x in range(W)])
    row = side = None
    if oneway:                     # comb bar rows alternate east and west (the bottom one west round a perimeter)
        assert pattern == "comb" and sides == 2 and oneway in ("rows", "loop", "perimeter")
        flip = -1 if oneway == "perimeter" else 1
        def row(u):
            kind = first[tile[u]][0]
            return (1 if kind == "ring" else 0 if kind not in ("bar", "bay")
                    else flip * (1 if (u // W) // (2 * k + 1) % 2 == 0 else -1))
        side = lambda u: "L" if u % W < cross else "R" if u % W >= W - cross else None
    return _finish(f"{pattern} 1×{k}", nbrs, tile, aisle_tile, pos, _port_units(idx, W, H, ports, sides),
                   row=row, side=side, loop=oneway if oneway in ("loop", "perimeter") else "")


def hex_floor(W: int = 38, H: int = 43, ports: int = 4, sides: int = 1, cross: int = 1,
              oneway: str = "") -> Floor:
    """Hexagons of area 1 in offset rows; every third row aisle, first column (and last, if
    ``sides`` = 2) a cross aisle."""
    s = sqrt(2 / sqrt(3))                                              # centre spacing at area 1
    idx = lambda q, r: r * W + q
    nbrs = []
    for r in range(H):
        for q in range(W):
            o = r % 2
            cand = [(q - 1, r), (q + 1, r), (q - 1 + o, r - 1), (q + o, r - 1), (q - 1 + o, r + 1), (q + o, r + 1)]
            nbrs.append([idx(a, b) for a, b in cand if 0 <= a < W and 0 <= b < H])
    tile = list(range(W * H))
    pos = np.array([((q + 0.5 * (r % 2) + 0.5) * s, (r * sqrt(3) / 2 + 0.5) * s) for r in range(H) for q in range(W)])
    side = lambda u: u % W < cross or (sides == 2 and u % W >= W - cross)
    row = lr = None
    perim = oneway == "perimeter"
    aisle_row = lambda r: r % 3 == 0 or (perim and r == H - 1)       # round a perimeter the top row is aisle too
    if oneway:                     # aisle rows alternate east and west (round a perimeter: bottom west, top east)
        assert sides == 2 and oneway in ("rows", "loop", "perimeter")
        def row(u):
            r = u // W
            if side(u) or not aisle_row(r):
                return 0
            if perim and r == H - 1:
                return 1
            return (-1 if perim else 1) * (1 if r // 3 % 2 == 0 else -1)
        lr = lambda u: "L" if u % W < cross else "R" if u % W >= W - cross else None
    return _finish("hexagons", nbrs, tile, lambda u: side(u) or aisle_row(u // W), pos,
                   _port_units(idx, W, H, ports, sides), s, row, lr,
                   oneway if oneway in ("loop", "perimeter") else "")


def _stack_floor(name, W, H, pos, step, links, ring, stack, ports, lanes, idx) -> Floor:
    """A stack grid from its side links. ``lanes="oneway"``: the given one-way lines plus a one-way
    ring road; ``lanes="open"``: every link two-way (for a reservation controller, which books moves
    so robots never meet head-on)."""
    on_ring = {idx(*c) for c in ring}
    arcs = [set() for _ in range(W * H)]
    if lanes == "open":
        for u, v in links:
            arcs[u].add(v)
            arcs[v].add(u)
    else:
        for a, b in zip(ring, ring[1:] + ring[:1]):                  # the ring road, anticlockwise
            arcs[idx(*a)].add(idx(*b))
        for u, v in links:
            if not (u in on_ring and v in on_ring):
                arcs[u].add(v)
    back = [set() for _ in range(W * H)]
    for u, vs in enumerate(arcs):
        for v in vs:
            back[v].add(u)
    nbrs = tuple(tuple(sorted(arcs[u] | back[u])) for u in range(W * H))
    return Floor(name, nbrs, tuple(range(W * H)), np.ones(W * H, bool), pos,
                 tuple(_port_units(idx, W, H, ports, 2)), step, None, tuple(tuple(sorted(a)) for a in arcs),
                 stack, frozenset(on_ring))


def _ring(W: int, H: int) -> list[tuple[int, int]]:
    return ([(x, 0) for x in range(W)] + [(W - 1, r) for r in range(1, H)]
            + [(x, H - 1) for x in range(W - 2, -1, -1)] + [(0, r) for r in range(H - 2, 0, -1)])


def square_stack_grid(W: int = 40, H: int = 40, stack: int = 4, ports: int = 8, lanes: str = "oneway") -> Floor:
    """Square cells of area 1, every one a stack of ``stack`` bins, robots on top. One-way lanes:
    rows and columns alternate direction, with a one-way ring road; ports on the left and right
    edges."""
    idx = lambda x, y: y * W + x
    pos = np.array([(x + 0.5, y + 0.5) for y in range(H) for x in range(W)])
    links = []
    for y in range(H):
        for x in range(W):
            sx = 1 if y % 2 == 0 else -1                             # row direction
            sy = 1 if x % 2 == 0 else -1                             # column direction
            for nx, ny in ((x + sx, y), (x, y + sy)):
                if 0 <= nx < W and 0 <= ny < H:
                    links.append((idx(x, y), idx(nx, ny)))
    return _stack_floor(f"square stack grid ×{stack}" + (" (open)" if lanes == "open" else ""), W, H, pos, 1.0,
                        links, _ring(W, H), stack, ports, lanes, idx)


def hex_stack_grid(W: int = 38, H: int = 43, stack: int = 4, ports: int = 8, lanes: str = "oneway") -> Floor:
    """Hexagonal cells of area 1 in offset rows, every one a stack of ``stack`` bins, robots on top:
    alternating one-way lines along three axes and a one-way ring road; ports on the left and right
    edges of the ring."""
    s = sqrt(2 / sqrt(3))
    idx = lambda q, r: r * W + q
    inside = lambda q, r: 0 <= q < W and 0 <= r < H
    pos = np.array([((q + 0.5 * (r % 2) + 0.5) * s, (r * sqrt(3) / 2 + 0.5) * s) for r in range(H) for q in range(W)])
    axial = lambda x, r: (x - (r - (r & 1)) // 2, r)
    offset = lambda a, r: (a + (r - (r & 1)) // 2, r)
    links = []
    for r in range(H):
        for x in range(W):
            a, _ = axial(x, r)
            for dq, dr, line in ((1, 0, r), (0, 1, a), (-1, 1, a + r)):   # axes at 0°, 60°, 120°
                sign = 1 if line % 2 == 0 else -1
                nx, nr = offset(a + sign * dq, r + sign * dr)
                if inside(nx, nr):
                    links.append((idx(x, r), idx(nx, nr)))
    return _stack_floor(f"hex stack grid ×{stack}" + (" (open)" if lanes == "open" else ""), W, H, pos, s,
                        links, _ring(W, H), stack, ports, lanes, idx)


def _bfs(f: Floor, goal: int) -> np.ndarray:
    return _bfs_avoiding(f, goal, ())


def _bfs_avoiding(f: Floor, goal: int, blocked) -> np.ndarray:
    """Steps to ``goal`` from every unit, along legal moves, never passing through ``blocked``."""
    dist = np.full(f.n, 1 << 30)
    dist[goal] = 0
    queue = deque([goal])
    while queue:
        u = queue.popleft()
        for v in f.pred[u]:
            if v not in blocked and dist[v] > dist[u] + 1:
                dist[v] = dist[u] + 1
                queue.append(v)
    return dist


ABC = ((0.2, 0.8), (0.3, 0.15), (0.5, 0.05))       # (share of SKUs, share of picks) per class


def dig_time(depth: int, handling: int, lift: float = 0, climb: int | None = None) -> float:
    """Extra ticks to dig out a bin at ``depth`` (1 = top or face): move the bins above it out and
    back, and drive the gripper ``climb`` levels up and down (depth², as in a stack, by default)."""
    return 2 * handling * (depth - 1) + 2 * lift * (depth * depth if climb is None else climb)


def slot(f: Floor, bins: list[tuple[int, ...]], policy: str, handling: int, rng,
         abc=ABC, lift: float = 0) -> np.ndarray:
    """Class index (0 = A, 1 = B, 2 = C) of every bin, in ``bins`` order."""
    counts = np.diff(np.round(np.cumsum([0] + [s for s, _ in abc]) * len(bins)).astype(int))
    labels = np.repeat(np.arange(len(abc)), counts)
    if policy == "random":
        return rng.permutation(labels)
    each = np.array([_bfs(f, p) for p in f.ports])
    cost = np.array([2 * each[:, b[1]].min() * f.step + dig_time(b[2], handling, lift, *b[3:4]) for b in bins])
    order = np.argsort(cost, kind="stable")
    if policy == "balanced":       # equal shares of every class per port: deal each port's bins in turn
        home = np.array([each[:, b[1]].argmin() for b in bins])
        queues = [[b for b in order if home[b] == q] for q in range(len(f.ports))]
        order = [q[i] for i in range(max(map(len, queues))) for q in queues if i < len(q)]
    out = np.empty(len(bins), int)
    out[np.asarray(order)] = labels
    return out


SPARE = 0.05   # share of slots left empty under dynamic slotting


class IndexedStore:
    """Dynamic slotting: the index knows where every bin is, and bins move.

    Bins start where ABC slotting puts them, then ``SPARE`` of the slots are emptied, spread evenly
    over the floor (on a stack grid, by taking top bins). On each pick:

    - stack grid: the bins above the target are set once onto neighbouring stacks with room, h
      ticks each (2h if no neighbour has room, as when they are put back); the climb is λd², half
      the static 2λd², since nothing is restored;
    - racks: the bin's slot costs what it does under static slotting;
    - the picked bin then goes back to the top of the stack with room nearest a port (racks: the
      cheapest free slot). The return trip is not simulated, as under static slotting, where the
      bin returns to its own slot unseen.
    """

    def __init__(self, f: Floor, handling: int, abc, lift: float, rng):
        self.f, self.h, self.lift, self.rng = f, handling, lift, rng
        slots = f.slots()
        cls = slot(f, slots, "abc", handling, rng, abc, lift)
        self.home = np.min([_bfs(f, p) for p in f.ports], axis=0)
        spare = round(SPARE * len(slots))
        if f.stack:
            self.stacks = {c: [] for c in range(f.n) if c not in f.ports}
            for b in sorted(range(len(slots)), key=lambda b: -slots[b][2]):      # bottom first
                self.stacks[slots[b][1]].append(b)
            cells = sorted(self.stacks)
            gone, i = set(), 0
            while len(gone) < spare:                                             # even stride
                c = cells[(i * 7919) % len(cells)]
                if self.stacks[c]:
                    gone.add(self.stacks[c].pop())
                i += 1
            self.where = {b: c for c, st in self.stacks.items() for b in st}
        else:
            self.cost = np.array([2 * self.home[a] * f.step + dig_time(d, handling, lift, c) for _, a, d, c in slots])
            stride = np.arange(spare) * len(slots) // max(spare, 1)
            gone = set(stride.tolist()) if spare else set()
            self.where = {b: b for b in range(len(slots)) if b not in gone}      # bin -> slot
            self.free = [(self.cost[s], s) for s in gone]
            heapq.heapify(self.free)
            self.slots = slots
        self.members = [[b for b in np.flatnonzero(cls == k) if b not in gone] for k in range(len(abc))]
        self.share = np.array([p for _, p in abc])

    @property
    def bins(self) -> int:
        return len(self.where)

    def draw(self):
        m = self.members[self.rng.choice(len(self.share), p=self.share)]
        b = m[self.rng.integers(len(m))]
        return self._stack_pick(b) if self.f.stack else self._rack_pick(b)

    def _rack_pick(self, b):
        s = self.where[b]
        _, acc, d, c = self.slots[s]
        t = heapq.heapreplace(self.free, (self.cost[s], s))[1]                  # cheapest free slot
        self.where[b] = t
        return acc, 1 + round(dig_time(d, self.h, self.lift, c))

    def _stack_pick(self, b):
        f, H = self.f, self.f.stack
        c = self.where[b]
        st = self.stacks[c]
        i = st.index(b)
        d = len(st) - i                                                          # 1 = top
        cost, kept = self.lift * d * d, []
        for x in reversed(st[i + 1:]):                                           # top first
            room = [v for v in f.nbrs[c] if v in self.stacks and len(self.stacks[v]) < H]
            if room:
                v = min(room)
                self.stacks[v].append(x)
                self.where[x] = v
                cost += self.h
            else:
                kept.append(x)
                cost += 2 * self.h
        self.stacks[c] = st[:i] + kept[::-1]
        r = min((v for v, w in self.stacks.items() if len(w) < H), key=lambda v: (self.home[v], v))
        self.stacks[r].append(b)
        self.where[b] = r
        return c, 1 + round(cost)


def _tasks(f: Floor, handling: int, slotting: str, abc, lift: float, rng):
    """A draw() of the next pick, (access unit, ticks spent there), by class share, then uniformly in
    the class. ``slotting="dynamic"`` uses an ``IndexedStore``."""
    if slotting == "dynamic":
        return IndexedStore(f, handling, abc, lift, rng).draw
    bins = f.slots()
    cls = slot(f, bins, slotting, handling, rng, abc, lift)
    members = [np.flatnonzero(cls == c) for c in range(len(abc))]
    share = np.array([p for _, p in abc])

    def draw():
        m = members[rng.choice(len(share), p=share)]
        _, acc, d, h = bins[m[rng.integers(len(m))]]
        return acc, 1 + round(dig_time(d, handling, lift, h))
    return draw


def simulate(f: Floor, robots: int, ticks: int = 3000, warmup: int = 500, handling: int = 1,
             seed: int = 0, record: int = 0, slotting: str = "random", abc=ABC, passing: int = 2,
             detour: bool = False, lift: float = 0, fallback: int | None = 15) -> dict:
    """Returns picks per 1000 time units, mean cycle time, and (if ``record``) the first
    ``record`` ticks of robot positions."""
    rng = np.random.default_rng(seed)
    draw = _tasks(f, handling, slotting, abc, lift, rng)
    maps: dict[int, np.ndarray] = {}
    dist = lambda g: maps[g] if g in maps else maps.setdefault(g, _bfs(f, g))
    port_set = set(f.ports)
    pos = [f.ports[i % len(f.ports)] for i in range(robots)]
    occ: dict[int, int] = {}
    goal, phase, timer, wait, depth, started = [0] * robots, ["go"] * robots, [i % 7 for i in range(robots)], [0] * robots, [1] * robots, [0] * robots

    via: list[np.ndarray | None] = [None] * robots     # a detour route, kept until the goal changes
    detours: dict[tuple, np.ndarray] = {}

    def new_task(i, t):
        via[i] = None
        acc, d = draw()
        goal[i], depth[i], phase[i], started[i] = acc, d, "go", t

    for i in range(robots):
        new_task(i, 0)
    picks, cycles, frames = 0, [], []
    swaps, behind_busy, detoured = Counter(), 0, 0                  # diagnostics, after warmup
    escapes, late = 0, 0                                            # late: picks in the last quarter

    def preferred(i):
        dg = dist(goal[i]) if via[i] is None else via[i]
        return [v for v in f.succ[pos[i]] if dg[v] == dg[pos[i]] - 1]

    for t in range(ticks):
        moved = set()                                   # one move per robot per tick
        for i in rng.permutation(robots):
            if timer[i] > 0:
                timer[i] -= 1
                continue
            if pos[i] == goal[i]:
                if phase[i] == "go":
                    phase[i], timer[i] = "back", depth[i]
                    via[i] = None
                    goal[i] = min(f.ports, key=lambda p: dist(p)[pos[i]])
                else:                                   # at the port: drop and start again
                    if t >= warmup:
                        picks += 1
                        cycles.append(t - started[i])
                    late += t >= ticks - (ticks - warmup) // 4
                    timer[i] = 1
                    new_task(i, t)
                continue
            options = preferred(i)
            free = [v for v in options if v in port_set or v not in occ]
            if not free:
                j = next((occ[v] for v in options if v in occ and timer[occ[v]] == 0 and occ[v] not in moved
                          and pos[i] in preferred(occ[v])), None)
                if j is not None:                       # head-on: pass at a cost
                    a, b = pos[i], pos[j]
                    pos[i], pos[j] = b, a
                    if a not in port_set: occ[a] = j
                    if b not in port_set: occ[b] = i
                    timer[i] = timer[j] = passing
                    moved |= {i, j}
                    if t >= warmup:
                        swaps[min(a, b)] += 1
                    continue
                busy = frozenset(v for v in options if v in occ and timer[occ[v]] > 0 and v != goal[i])
                if busy and not free and t >= warmup:
                    behind_busy += 1
                if detour and busy:                     # go round a busy robot if that is quicker
                    key = (goal[i], busy)
                    dB = detours[key] if key in detours else detours.setdefault(key, _bfs_avoiding(f, goal[i], busy))
                    if dB[pos[i]] - dist(goal[i])[pos[i]] < min(timer[occ[v]] for v in busy):
                        via[i] = dB
                        detoured += t >= warmup
                        free = [v for v in preferred(i) if v in port_set or v not in occ]
            if not free:
                wait[i] += 1
                if fallback is None or wait[i] < fallback:
                    continue
                free = [v for v in f.succ[pos[i]] if v in port_set or v not in occ]
                escapes += bool(free) and t >= warmup
            if not free:
                continue
            v = free[rng.integers(len(free))]
            occ.pop(pos[i], None)
            pos[i], wait[i] = v, 0
            moved.add(i)
            if v not in port_set:
                occ[v] = i
        if t < record:
            frames.append(list(pos))
    span = (ticks - warmup) * f.step
    return {"throughput": 1000 * picks / span, "cycle": float(np.mean(cycles)) * f.step if cycles else None,
            "frames": frames, "swaps": sum(swaps.values()), "swap_units": swaps, "behind_busy": behind_busy,
            "detours": detoured, "escapes": escapes, "late_picks": late}


def simulate_reserved(f: Floor, robots: int, ticks: int = 3000, warmup: int = 500, handling: int = 1,
                      seed: int = 0, record: int = 0, slotting: str = "random", abc=ABC,
                      lift: float = 0, budget: int | None = None, stats: dict | None = None) -> dict:
    """Robots under a reservation controller. Each robot, idle at a port, books a whole trip in a
    space-time table: earliest route to its bin (A* over cell and tick), the bin's cell for the dig,
    and a route back to the nearest reachable port, never using a cell-tick or a swap already
    booked. A robot that cannot book now tries again next tick; with ``budget``, a search that pops
    more than ``budget`` states also gives up until next tick. ``stats``, if given, receives the most
    states any successful search popped, ``time`` the robot-ticks after warm-up spent driving,
    digging (lifting and moving bins aside at the bin's cell), waiting on a route and at a port, and
    ``states`` one letter per robot (r, d, w, p) for each recorded tick. Same returns as ``simulate``."""
    rng = np.random.default_rng(seed)
    draw = _tasks(f, handling, slotting, abc, lift, rng)
    maps: dict[int, np.ndarray] = {}
    dist = lambda g: maps[g] if g in maps else maps.setdefault(g, _bfs(f, g))
    ports = set(f.ports)
    home = np.min([dist(p) for p in f.ports], axis=0)                 # steps to the nearest port
    booked: dict[tuple[int, int], int] = {}                           # (cell, tick) -> robot

    def free(i, u, v, t):                       # may robot i step u -> v, arriving at tick t?
        if v in ports:
            return True
        k = booked.get((v, t))
        return (k is None or k == i) and not (booked.get((v, t - 1), -1) == booked.get((u, t), -2) != i)

    def plan(i, start, t0, goal, dwell):
        """Cells from tick t0 + 1 to a port, or None."""
        h = lambda c, ph: home[c] if ph else dist(goal)[c] + dwell + home[goal]
        limit = t0 + 4 * h(start, 0) + 200
        heap, seen, back = [(h(start, 0), 0, start, t0, 0)], set(), {}
        n = 0
        while heap:
            _, _, c, t, ph = heapq.heappop(heap)
            if (c, t, ph) in seen or t > limit:
                continue
            seen.add((c, t, ph))
            if budget is not None and len(seen) > budget:
                return None
            if ph and c in ports and t > t0:
                if stats is not None:
                    stats["max_popped"] = max(stats.get("max_popped", 0), len(seen))
                return _unroll(back, (c, t, ph), t0)
            nxt = []
            if not ph and c == goal and all(free(i, c, c, t + j) for j in range(1, dwell + 1)):
                nxt.append((c, t + dwell, 1))                          # dig here, then head home
            if c not in ports and free(i, c, c, t + 1):
                nxt.append((c, t + 1, ph))                             # wait
            nxt += [(v, t + 1, ph) for v in f.succ[c] if free(i, c, v, t + 1)]
            for key in nxt:
                if key not in seen and key not in back:
                    back[key] = (c, t, ph)
                    n += 1
                    heapq.heappush(heap, (key[1] + h(key[0], key[2]), n, *key))
        return None

    def _unroll(back, key, t0):
        cells = {}
        while key in back:
            prev = back[key]
            for tt in range(prev[1] + 1, key[1] + 1):                  # a dig spans several ticks
                cells[tt] = key[0]
            key = prev
        return [cells[t] for t in range(t0 + 1, max(cells) + 1)]

    at = [f.ports[i % len(f.ports)] for i in range(robots)]
    route: list[list[int]] = [[] for _ in range(robots)]               # cells from the next tick on
    task = [None] * robots
    started, ready = [0] * robots, [i % 7 for i in range(robots)]
    picks, cycles, frames, late = 0, [], [], 0
    digging = [0] * robots                                              # dig ticks left
    time, states = dict.fromkeys(("drive", "dig", "wait", "port"), 0), []
    for t in range(ticks):
        for i in rng.permutation(robots):
            if route[i] or t < ready[i]:
                continue
            if task[i] is None:
                task[i], started[i] = draw(), t
            goal, d = task[i]
            cells = plan(i, at[i], t, goal, d)
            if cells is None:
                continue                                                # wait at the port, try again
            for j, c in enumerate(cells, t + 1):
                if c not in ports:
                    booked[(c, j)] = i
            route[i], digging[i] = cells, d
        now = []
        for i in range(robots):
            if not route[i]:
                state = "port"
            elif route[i][0] != at[i]:
                state = "drive"
            elif at[i] == task[i][0] and digging[i]:
                state, digging[i] = "dig", digging[i] - 1
            else:
                state = "wait"
            time[state] += t >= warmup
            now.append(state[0].replace("d", "r") if state == "drive" else state[0])
            if route[i]:
                at[i] = route[i].pop(0)
                if not route[i]:                                        # home: drop (1 tick) and start again
                    if t >= warmup:
                        picks += 1
                        cycles.append(t + 1 - started[i])
                    late += t >= ticks - (ticks - warmup) // 4
                    task[i], ready[i] = None, t + 2
        if t % 200 == 0:
            for key in [k for k in booked if k[1] < t]:
                del booked[key]
        if t < record:
            frames.append(list(at))
            states.append("".join(now))
    if stats is not None:
        stats.update(time=time, states=states)
    span = (ticks - warmup) * f.step
    return {"throughput": 1000 * picks / span, "cycle": float(np.mean(cycles)) * f.step if cycles else None,
            "frames": frames, "late_picks": late}
