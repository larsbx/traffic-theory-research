import numpy as np
import pytest

from bml.exhaustive import FREE, JAM, MIXED, classify_all, decode
from bml.extremal import max_free
from bml.model import CLASSIC, TRAIN, step
from bml.symmetry import (by_class, fixed_states, orbit_counts_burnside,
                          orbit_counts_direct, total_orbits)

SIZES = [(h, w) for h in range(1, 5) for w in range(1, 5) if h * w <= 12]


@pytest.mark.parametrize("rule", [CLASSIC, TRAIN])
def test_step_commutes_with_every_translation(rule):
    rng = np.random.default_rng(7)
    for h, w in [(3, 4), (4, 3), (2, 5)]:
        s = rng.integers(0, 3, size=(20, h, w)).astype(np.int8)
        for b in range(h):
            for a in range(w):
                shifted = np.roll(s, (b, a), axis=(1, 2))
                assert np.array_equal(step(shifted, rule)[0],
                                      np.roll(step(s, rule)[0], (b, a), axis=(1, 2)))


@pytest.mark.parametrize("h,w", SIZES)
@pytest.mark.parametrize("rule", [CLASSIC, TRAIN])
def test_direct_equals_burnside(h, w, rule):
    c = classify_all(h, w, rule)
    direct = orbit_counts_direct(c)
    assert direct == orbit_counts_burnside(c)
    assert sum(direct.values()) == total_orbits(h, w)


def test_fixed_states_are_fixed():
    for b, a in [(0, 0), (1, 2), (2, 0), (3, 3), (0, 3)]:
        s = decode(fixed_states(4, 3, b, a), 4, 3)
        assert np.array_equal(np.roll(s, (b, a), axis=(1, 2)), s)


def test_total_orbits_small_values():
    # 1×n: necklaces with 3 colours (OEIS A000031: 3, 6, 11, 24, 51, 130)
    assert [total_orbits(1, n) for n in range(1, 7)] == [3, 6, 11, 24, 51, 130]
    assert total_orbits(2, 2) == (81 + 9 + 9 + 9) // 4


@pytest.mark.parametrize("h,w", [(2, 3), (3, 3), (3, 4), (4, 3)])
def test_densest_free_flow_orbits_are_counted(h, w):
    """Orbit counts at the Theorem F capacity are positive and consistent."""
    counts = orbit_counts_direct(classify_all(h, w))
    at_max = sum(v for (cls, e, n), v in counts.items() if cls == FREE and e + n == max_free(h, w))
    above = sum(v for (cls, e, n), v in counts.items() if cls == FREE and e + n > max_free(h, w))
    assert at_max > 0 and above == 0
    assert set(by_class(counts)) <= {JAM, FREE, MIXED}
