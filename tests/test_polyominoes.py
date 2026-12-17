from math import pi, sqrt

import numpy as np
import pytest

from warehouse.layout import charge_bound, is_accessible
from warehouse.polyominoes import basketweave, basketweave_layout, polyomino_tiling

KS = range(2, 8)


def test_unit_squares_give_the_square_grid():
    g = polyomino_tiling("squares", (2, 1), [[(0, 0)], [(1, 0)]])
    assert g.degrees() == [4, 4]
    assert len(g.cycles) == 2 and {len(c) for c in g.cycles} == {4}   # 4 tiles around each point


@pytest.mark.parametrize("k", KS)
def test_basketweave_is_a_tiling_with_symmetric_adjacency(k):
    g = basketweave(k)
    assert g.k == 4 * k and set(g.area) == {float(k)}
    f = g.torus(3)
    assert all(c in f.nbr_sets[d] for c in range(f.n) for d in f.nbrs[c])
    # outer bricks touch a whole block side: k ends, one long-side neighbour, two ends
    assert max(g.degrees()) == (k + 3 if k > 2 else 5)


@pytest.mark.parametrize("k", KS)
@pytest.mark.parametrize("n", (4, 6))
def test_the_first_brick_of_each_block_is_an_accessible_layout_with_aisle_share_one_over_k(k, n):
    f, aisle = basketweave_layout(k, n)
    assert is_accessible(f, aisle) and f.winds(aisle, 0)
    assert aisle.sum() == 4 * n * n + n - 1                    # one per block, n − 1 bridges


@pytest.mark.parametrize("k", KS)
def test_w5_on_the_basketweave_is_one_minus_one_over_k_plus_one(k):
    f = basketweave(k).torus(4)
    assert charge_bound(f, f.area) == pytest.approx(1 - 1 / (k + 1))


@pytest.mark.parametrize("k", KS)
def test_degree_bound_of_theorem_e(k):
    """Δ ≤ 2πD²/A: neighbours are disjoint congruent copies inside the D-neighbourhood."""
    area, diam2 = k, k * k + 1
    assert max(basketweave(k).degrees()) <= 2 * pi * diam2 / area


@pytest.mark.parametrize("k", (5, 6, 7))
def test_w6_settles_the_long_basketweaves_at_one_minus_one_over_k(k):
    pytest.importorskip("ortools")
    from warehouse.optimize import lp_bound
    assert lp_bound(basketweave(k)) == pytest.approx(1 - 1 / k, abs=1e-6)


def test_the_hexagon_constant():
    """Aisle share × D²/A: 1/3 · 4 / (3√3/2) for the regular hexagon of side 1."""
    assert (1 / 3) * 4 / (3 * sqrt(3) / 2) == pytest.approx(8 / (9 * sqrt(3)))


@pytest.mark.parametrize("k", KS)
@pytest.mark.parametrize("n", (4, 6))
def test_the_comb_bars_are_an_accessible_layout_with_aisle_share_one_over_2k_plus_1(k, n):
    from warehouse.polyominoes import comb_layout
    f, aisle = comb_layout(k, n)
    assert is_accessible(f, aisle) and f.winds(aisle, 0)
    assert aisle.sum() == n * n + 2 * (n - 1)                  # one bar per period, 2-brick bridges


@pytest.mark.parametrize("k", KS)
def test_w5_settles_the_comb_exactly(k):
    """κ = 2k + 1 (2k bricks and the far bar), so W5 gives 1 − 1/(2k + 1), which the layout
    attains."""
    from warehouse.polyominoes import comb
    f = comb(k).torus(4)
    assert charge_bound(f, f.area) == pytest.approx(1 - 1 / (2 * k + 1))


def test_perimeter_lemma_per_le_2d_plus_4a_over_d():
    """per ≤ 2D + 4A/D for convex sets: rectangles 1×k, the regular hexagon, the unit disk."""
    shapes = [(2 * (k + 1), sqrt(k * k + 1), k) for k in range(1, 50)]
    shapes += [(6.0, 2.0, 3 * sqrt(3) / 2), (pi, 1.0, pi / 4)]
    assert all(per <= 2 * d + 4 * a / d + 1e-12 and per <= pi * d + 1e-12 for per, d, a in shapes)


def test_lower_constant_is_4_over_7pi_plus_2_at_the_crossover():
    """c ≥ 1/f(x), f(x) = min(π, 2 + 4x) + π − x on 0 < x ≤ π/4; max f at x = (π − 2)/4."""
    xs = np.linspace(1e-6, pi / 4, 100001)
    f = np.minimum(pi, 2 + 4 * xs) + pi - xs
    assert 1 / f.max() == pytest.approx(4 / (7 * pi + 2), rel=1e-6)
    assert xs[f.argmax()] == pytest.approx((pi - 2) / 4, abs=1e-4)


def test_best_comb_constant_is_17_over_36():
    c = {k: (k * k + 1) / (k * (2 * k + 1)) for k in range(1, 200)}
    assert min(c, key=c.get) == 4 and c[4] == pytest.approx(17 / 36)
