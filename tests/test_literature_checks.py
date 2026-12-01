"""Executable checks behind the 2026-11-29 novelty audit (§3.1, §3.2).

§3.1  Shi (1995, 1999) bounds the density of a moving configuration on N×N by about 1/2.
      The CLASSIC maximiser of Theorem F moves every car at every step at density 2/3.
§3.2  Austin–Benjamini Prop 8 tests a necessary condition for stuck states (an E car in
      every column and an N car in every row) at time 0 only. Neither count is conserved;
      the conserved profiles are the transposes. The witnesses below violate the condition
      at time 0 and are stuck a few rounds later.
"""
import numpy as np
import pytest

from bml.model import CLASSIC, TRAIN, EAST, NORTH, step, is_fixed
from bml.extremal import dynamically_free, max_free_config, is_stuck


def ab_condition(s: np.ndarray) -> bool:
    """E car in every column and N car in every row (AB Prop 6, (⇒))."""
    return bool((s == EAST).any(axis=0).all() and (s == NORTH).any(axis=1).all())


def stuck(s: np.ndarray, rule: str) -> bool:
    return bool((s != 0).any()) and (is_fixed(s) if rule == CLASSIC else is_stuck(s, TRAIN))


def orbit(s: np.ndarray, rule: str, rounds: int) -> list[np.ndarray]:
    states = [s]
    for _ in range(rounds):
        states.append(step(states[-1], rule)[0])
    return states


@pytest.mark.parametrize("side", [3, 6, 9, 12])
def test_free_flow_reaches_density_two_thirds(side):
    s = max_free_config(side, side)
    assert 3 * int((s != 0).sum()) == 2 * side * side
    assert dynamically_free(s)


WITNESSES = [  # (rule, rows y = 0..2, rounds to stuck)
    (CLASSIC, [[1, 2, 0], [1, 2, 2], [1, 1, 0]], 2),
    (TRAIN, [[2, 1, 1], [0, 2, 1], [2, 2, 2]], 1),
]


@pytest.mark.parametrize("rule,rows,k", WITNESSES)
def test_time_zero_lane_condition_does_not_control_later_stuckness(rule, rows, k):
    states = orbit(np.array(rows, np.int8), rule, k)
    assert not ab_condition(states[0])
    assert not any(stuck(t, rule) for t in states[:-1])
    assert stuck(states[-1], rule) and ab_condition(states[-1])


@pytest.mark.parametrize("rule,rows,k", WITNESSES)
def test_conserved_profiles_are_the_transposes(rule, rows, k):
    states = orbit(np.array(rows, np.int8), rule, k)
    profile = lambda t, sp, ax: tuple((t == sp).sum(axis=ax))
    for t in states:
        assert profile(t, EAST, 1) == profile(states[0], EAST, 1)    # E per row
        assert profile(t, NORTH, 0) == profile(states[0], NORTH, 0)  # N per column
    assert (profile(states[-1], EAST, 0) != profile(states[0], EAST, 0)
            or profile(states[-1], NORTH, 1) != profile(states[0], NORTH, 1))
