"""Stack heights (formal/lean/BML/FleetStacks.lean) on the reference kernel."""
import pytest

from bml.fleet import Fleet, random_run, ring, torus, with_heights
from bml.stacks import closed_run, designs, threshold
from tests.test_fleet import _check_deadlines

LAYOUTS = {"torus6": (torus(6, 6), 6), "torus5x7": (torus(5, 7), 5), "ring12": (ring(12), 12)}
CASES = [(name, H, spread, seed) for name in LAYOUTS for H in (2, 3) for spread in (1, 2)
         for seed in range(4)]


@pytest.mark.parametrize("name", LAYOUTS)
@pytest.mark.parametrize("H", [1, 2, 3, 5])
def test_single_height_threshold_is_H_times_girth(name, H):
    layout, girth = LAYOUTS[name]
    assert threshold(designs(layout, H, 0, 0)["single"]) == H * girth


@pytest.mark.parametrize("name,H,spread,seed", CASES)
def test_offload_absorbs_the_difference(name, H, spread, seed):
    layout, girth = LAYOUTS[name]
    d = designs(layout, H, spread, seed)
    assert threshold(d["offload"]) >= threshold(d["single"]) == H * girth
    shortfall = sum(max(0, H - d["variable"].kappa(c)) for c in layout.cells)
    assert threshold(d["variable"]) >= H * girth - shortfall  # cycle_deficit, crudely


@pytest.mark.parametrize("name,H,spread,seed", CASES)
def test_raising_a_stack_never_lowers_the_threshold(name, H, spread, seed):
    layout, _ = LAYOUTS[name]
    v = designs(layout, H, spread, seed)["variable"]
    for c in layout.cells[:5]:
        raised = with_heights(layout, {**v.height, c: v.kappa(c) + 1})
        assert threshold(raised) >= threshold(v)


@pytest.mark.parametrize("H", [1, 2, 4])
def test_threshold_is_tight_a_full_ring_stalls(H):
    """Fill every stack of the ring, each unit heading for the next position: no one moves."""
    layout = with_heights(ring(6), {c: H for c in range(6)})
    pos, goal = {}, {}
    for c in range(6):
        for _ in range(H):
            r = len(pos)
            pos[r], goal[r] = c, (c + 1) % 6
    assert len(pos) == threshold(layout)
    fleet = Fleet(layout, pos, goal, {r: 0 for r in pos})
    moved, _ = fleet.step()
    assert moved == set()


@pytest.mark.parametrize("name,H,spread,seed", CASES[::3])
def test_closed_fleet_below_threshold_never_stalls(name, H, spread, seed):
    layout, _ = LAYOUTS[name]
    for d in designs(layout, H, spread, seed).values():
        assert closed_run(d, threshold(d) - 1, 150, seed)["stalled_steps"] == 0


@pytest.mark.parametrize("name,H,spread,seed", CASES[::2])
def test_certified_deadline_on_stacked_runs(name, H, spread, seed):
    layout, _ = LAYOUTS[name]
    v = designs(layout, H, spread, seed)["variable"]
    _check_deadlines(v, random_run(v, 120, 0.6, seed))
