from collections import Counter

import numpy as np

import pytest

from warehouse.picking import _bfs, hex_floor, simulate, square_floor

FLOORS = {f.name: f for f in [square_floor("comb", k, 20, 20) for k in (1, 2, 4)]
          + [square_floor("basketweave", k, 20, 20) for k in (2, 4)] + [hex_floor(16, 18)]}


@pytest.mark.parametrize("name", FLOORS)
def test_aisles_are_connected_and_every_bin_has_an_aisle_face(name):
    f = FLOORS[name]
    dist = _bfs(f, f.ports[0])
    assert all(dist[u] < 1 << 29 for u in range(f.n) if f.aisle[u])
    bins = f.bins()
    assert len(bins) == (~f.aisle).sum() > 0
    for b, acc, depth in bins:
        assert f.aisle[acc] and not f.aisle[b] and depth >= 1
        assert depth > 1 or acc in f.nbrs[b]


@pytest.mark.parametrize("k", (1, 2, 3, 4))
def test_comb_lanes_have_depths_one_to_k(k):
    f = square_floor("comb", k, 24, 24)
    assert max(d for _, _, d in f.bins()) == k
    assert Counter(d for _, _, d in f.bins())[1] >= Counter(d for _, _, d in f.bins())[k]


@pytest.mark.parametrize("name", FLOORS)
def test_no_two_robots_share_a_unit_outside_the_ports(name):
    f = FLOORS[name]
    r = simulate(f, 12, ticks=400, warmup=0, record=400)
    for frame in r["frames"]:
        inside = [u for u in frame if u not in f.ports]
        assert len(inside) == len(set(inside)) and all(f.aisle[u] for u in frame)


def test_simulation_is_deterministic_and_picks():
    f = FLOORS["comb 1×2"]
    a, b = simulate(f, 4, 1500, 200, seed=3), simulate(f, 4, 1500, 200, seed=3)
    assert a["throughput"] == b["throughput"] > 0


def test_digging_costs_time():
    f = FLOORS["comb 1×4"]
    assert simulate(f, 1, 4000, 500, handling=10)["cycle"] > simulate(f, 1, 4000, 500, handling=1)["cycle"]


@pytest.mark.parametrize("name", FLOORS)
def test_abc_slotting_gives_class_a_the_cheapest_bins(name):
    import numpy as np
    from warehouse.picking import ABC, slot
    f = FLOORS[name]
    bins = f.bins()
    cls = slot(f, bins, "abc", 10, np.random.default_rng(0))
    assert [round((cls == c).mean(), 2) for c in range(3)] == pytest.approx([s for s, _ in ABC], abs=0.01)
    port = np.min([_bfs(f, p) for p in f.ports], axis=0)
    cost = np.array([2 * port[a] * f.step + 20 * (d - 1) for _, a, d in bins])
    assert cost[cls == 0].max() <= cost[cls == 1].min() and cost[cls == 1].max() <= cost[cls == 2].min()


def test_abc_slotting_beats_random_slotting():
    f = square_floor("comb", 3, 30, 30)
    kw = dict(robots=4, ticks=6000, warmup=500, handling=10, seed=1)
    assert simulate(f, slotting="abc", **kw)["throughput"] > 1.2 * simulate(f, slotting="random", **kw)["throughput"]


def test_two_sided_floors_put_ports_on_both_cross_aisles():
    f = square_floor("comb", 2, 20, 20, ports=8, sides=2)
    xs = sorted({int(f.pos[p][0]) for p in f.ports})
    assert len(f.ports) == 8 and xs == [0, 19] and all(f.aisle[p] for p in f.ports)
    h = hex_floor(16, 18, ports=6, sides=2)
    assert len(h.ports) == 6 and all(h.aisle[p] for p in h.ports)


def test_balanced_slotting_gives_every_port_the_same_number_of_a_items():
    import numpy as np
    from warehouse.picking import slot
    f = square_floor("comb", 2, 30, 30, ports=6, sides=2)
    bins = f.bins()
    each = np.array([_bfs(f, p) for p in f.ports])
    home = np.array([each[:, a].argmin() for _, a, _ in bins])
    a = np.bincount(home[slot(f, bins, "balanced", 10, np.random.default_rng(0)) == 0], minlength=6)
    assert a.max() - a.min() <= 1


def test_cross_aisle_width():
    f = square_floor("comb", 2, 20, 20, cross=2)
    assert all(f.aisle[y * 20 + x] for y in range(20) for x in (0, 1))
    assert len(f.bins()) < len(square_floor("comb", 2, 20, 20).bins())


ONE_WAY = {f"{kind} {mode}": make for mode in ("rows", "loop") for kind, make in (
    ("comb", lambda m=mode: square_floor("comb", 2, 20, 21, ports=4, sides=2, oneway=m)),
    ("hex", lambda m=mode: hex_floor(16, 18, ports=4, sides=2, oneway=m)))}


def _reach_from(f, s):
    seen, stack = {s}, [s]
    while stack:
        for v in f.succ[stack.pop()]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return seen


@pytest.mark.parametrize("name", ONE_WAY)
def test_one_way_aisles_are_strongly_connected_and_rows_alternate(name):
    f = ONE_WAY[name]()
    assert {int(np.sign(h[0])) for h in f.heading if h[0]} == {-1, 1}
    aisle = set(np.flatnonzero(f.aisle))
    for p in f.ports:
        assert _reach_from(f, p) >= aisle                      # ports reach every aisle unit
        d = _bfs(f, p)
        assert all(d[u] < 1 << 29 for u in aisle)              # and every aisle unit reaches the ports
    for u in aisle:                                            # no step against a heading
        for v in f.succ[u]:
            assert (f.pos[v] - f.pos[u]) @ f.heading[u] >= -1e-9


def test_the_loop_makes_cross_aisles_one_way():
    f = ONE_WAY["comb loop"]()
    assert any(tuple(h) == (0, 1) for h in f.heading) and any(tuple(h) == (0, -1) for h in f.heading)


@pytest.mark.parametrize("name", ONE_WAY)
def test_one_way_robots_respect_headings(name):
    f = ONE_WAY[name]()
    frames = simulate(f, 10, ticks=400, warmup=0, record=400)["frames"]
    for a, b in zip(frames, frames[1:]):
        for u, v in zip(a, b):
            assert u == v or v in f.succ[u]               # stay, or one legal step
