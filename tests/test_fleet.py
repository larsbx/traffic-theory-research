"""Theorem W (formal/lean/BML/FleetWait.lean, FleetZones.lean) on the reference fleet kernel."""
import pytest

from bml.fleet import Fleet, Layout, chained_loops, fleet_bound, random_run, torus, two_way_grid

LAYOUTS = {
    "torus4x5": torus(4, 5),
    "torus6x6": torus(6, 6),
    "loops": chained_loops([5, 8, 6]),
    "loops_small": chained_loops([3, 4]),
    "two_way": two_way_grid(4, 3),
}


def _check_deadlines(layout, hist):
    d_max = len(layout.cells)
    after = [0] * (len(hist) + 1)
    for t in reversed(range(len(hist))):
        after[t] = after[t + 1] + hist[t][3]
    for t, (pos, dist, phi), *_ in hist:
        for r in pos:
            bound = fleet_bound(phi, dist[r], d_max, after[t])
            nxt = next((i for i in range(len(hist) - t) if r in hist[t + i][2]), None)
            assert (nxt is None and len(hist) - t < bound) or (nxt is not None and nxt < bound)


@pytest.mark.parametrize("name", LAYOUTS)
@pytest.mark.parametrize("seed", range(15))
def test_certified_deadline_holds_on_gated_runs(name, seed):
    layout = LAYOUTS[name]
    _check_deadlines(layout, random_run(layout, 150, 0.4, seed))


@pytest.mark.parametrize("name", LAYOUTS)
@pytest.mark.parametrize("seed", range(10))
def test_zone_caps_hold_and_the_gated_scheduler_never_idles(name, seed):
    for _, (pos, _, _), moved, _, capped in random_run(LAYOUTS[name], 200, 0.6, seed):
        assert capped
        assert not pos or moved


def test_zones_are_loops_and_caps_add_up():
    layout = chained_loops([5, 8, 6])
    loop_caps = sorted(layout.cap[layout.zone[("loop", k, 0)]] for k in range(3))
    assert loop_caps == [5, 6, 8]
    zoned_capacity = sum(c - 1 for c in loop_caps)
    global_capacity = min(loop_caps) - 1
    assert (zoned_capacity, global_capacity) == (16, 4)
    for u, vs in layout.succ.items():  # cross-zone arcs climb the zone level
        for v in vs:
            if layout.zone[u] != layout.zone[v]:
                assert layout.level(layout.zone[u]) < layout.level(layout.zone[v])


def _stalled(layout, robots):
    fleet = Fleet(layout, {r: c for r, (c, _) in enumerate(robots)},
                  {r: g for r, (_, g) in enumerate(robots)}, {r: 0 for r in range(len(robots))})
    moved, _ = fleet.step()
    return moved == set()


@pytest.mark.parametrize("n", [3, 5, 8])
def test_zone_cap_is_tight_a_full_shortest_cycle_stalls(n):
    """cap(z) robots on the zone's shortest cycle, each heading for the next cell."""
    layout = chained_loops([n])
    ring = [("loop", 0, i) for i in range(n)]
    assert layout.cap[layout.zone[ring[0]]] == n
    assert _stalled(layout, [(ring[i], ring[(i + 1) % n]) for i in range(n)])


def test_two_way_aisles_head_on_pair_stalls():
    """Girth 2: two robots facing each other, each with its goal behind the other."""
    layout = two_way_grid(4, 1)
    assert set(layout.cap.values()) == {2}
    assert _stalled(layout, [((1, 0), (3, 0)), ((2, 0), (0, 0))])


def test_cycles_are_allowed_work_is_per_robot():
    """Two robots on a one-way ring, one of which must wrap; total work still falls."""
    layout = chained_loops([5], feeder=1)
    ring = [("loop", 0, i) for i in range(5)]
    fleet = Fleet(layout, {0: ring[0], 1: ring[2]}, {0: ring[4], 1: ring[1]}, {0: 0, 1: 0})
    before = fleet.potential()
    moved, _ = fleet.step()
    assert moved and fleet.potential() < before
    assert layout.dist_to(ring[1])[ring[2]] == 4
