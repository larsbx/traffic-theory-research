"""Theorem W (formal/lean/BML/FleetWait.lean) checked on the reference fleet kernel."""
import pytest

from bml.fleet import Fleet, fleet_bound, girth, random_run, torus_dist

SHAPES = [(3, 3), (4, 5), (6, 6), (7, 4), (9, 9)]


@pytest.mark.parametrize("w,h", SHAPES)
@pytest.mark.parametrize("seed", range(20))
def test_certified_deadline_holds_on_gated_runs(w, h, seed):
    hist = random_run(w, h, robots=girth(w, h), steps=150, arrival_rate=0.3, seed=seed)
    d_max = w - 1 + h - 1
    admitted_after = [0] * (len(hist) + 1)
    for t in reversed(range(len(hist))):
        admitted_after[t] = admitted_after[t + 1] + hist[t][3]
    for t, (pos, dist, phi), _, _ in hist:
        for r in pos:
            bound = fleet_bound(phi, dist[r], d_max, admitted_after[t])
            nxt = next((i for i in range(len(hist) - t) if r in hist[t + i][2]), None)
            assert nxt is None and len(hist) - t < bound or nxt is not None and nxt < bound


@pytest.mark.parametrize("w,h", SHAPES)
@pytest.mark.parametrize("seed", range(10))
def test_gate_keeps_population_below_girth_and_never_stalls(w, h, seed):
    for _, (pos, _, _), moved, _ in random_run(w, h, girth(w, h), 200, 0.5, seed):
        assert len(pos) < girth(w, h)
        assert not pos or moved


def test_cap_is_necessary_a_full_cycle_stalls():
    """g robots on a closed walk, each wanting the next cell: no one can act."""
    w = h = 4
    fleet = Fleet(w, h)
    for r in range(w):  # full east row, goals two cells ahead
        fleet.pos[r], fleet.goal[r], fleet.age[r] = (r, 0), ((r + 2) % w, 0), 0
    assert len(fleet.pos) == girth(w, h)
    moved, _ = fleet.step()
    assert moved == set()


def test_cycles_are_allowed_work_is_per_robot():
    """Two robots chase each other around a ring; total work still falls each step."""
    w, h = 5, 1
    fleet = Fleet(w, h)
    fleet.pos = {0: (0, 0), 1: (2, 0)}
    fleet.goal = {0: (4, 0), 1: (1, 0)}
    fleet.age = {0: 0, 1: 0}
    before = fleet.potential()
    moved, _ = fleet.step()
    assert moved and fleet.potential() < before
    assert torus_dist(w, h, (2, 0), (1, 0)) == 4  # robot 1 must wrap the cycle
