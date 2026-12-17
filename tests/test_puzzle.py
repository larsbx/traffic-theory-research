"""Puzzle-based storage: invariants of the movement rule and the retrieval loop."""
import numpy as np
import pytest

from warehouse.puzzle import Grid, grid, simulate_puzzle, _escort_path


def test_ports_on_left_and_right_edges():
    g = grid(10, 8, ports=4)
    assert len(set(g.ports)) == 4
    assert {p % 10 for p in g.ports} == {0, 9}


def test_escort_path_avoids_blocked_cells_and_ends_at_an_empty_cell():
    g = Grid(5, 1, ())
    empty = np.array([False, False, False, False, True])
    assert _escort_path(g, 0, empty, set()) == [0, 1, 2, 3, 4]
    assert _escort_path(g, 0, empty, {2}) is None


@pytest.mark.parametrize("chain", [True, False])
@pytest.mark.parametrize("escorts,inflight", [(3, 1), (12, 4), (40, 8)])
def test_frames_conserve_bins_and_move_one_side_step(chain, escorts, inflight):
    g = grid(12, 10, ports=4)
    r = simulate_puzzle(g, escorts, ticks=400, warmup=0, seed=1, chain=chain, inflight=inflight, record=400)
    frames = r["frames"]
    assert r["bins"] == g.n - escorts
    for a, b in zip(frames, frames[1:]):
        assert len(set(b.tolist())) == len(b), "two bins in one cell"
        for u, v in zip(a, b):
            if u != v:
                assert v in g.nbrs(int(u)), "a bin jumped"
        vacated = set(a.tolist()) - set(b.tolist())
        entered = set(b.tolist()) - set(a.tolist())
        assert len(vacated) == len(entered)
    assert r["throughput"] > 0


def test_one_bin_per_path_is_never_faster_than_chains():
    g = grid(16, 16, ports=4)
    fast = simulate_puzzle(g, 20, 1500, 300, seed=2, chain=True, inflight=2)
    slow = simulate_puzzle(g, 20, 1500, 300, seed=2, chain=False, inflight=2)
    assert fast["throughput"] >= slow["throughput"]


def test_deterministic():
    g = grid(12, 10, ports=4)
    a = simulate_puzzle(g, 10, 500, 100, seed=3, inflight=2)
    b = simulate_puzzle(g, 10, 500, 100, seed=3, inflight=2)
    assert a["throughput"] == b["throughput"] and a["time"] == b["time"]
