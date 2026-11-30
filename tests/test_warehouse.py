"""Warehouse layouts on square, hexagonal and triangular floors (TDD spec for `warehouse`;
docs/research/2026-11-30-warehouse-layouts.md)."""
from itertools import product
from math import pi, sqrt

import numpy as np
import pytest

from warehouse.lattice import LATTICES, Floor
from warehouse.layout import (
    density_bound, directed_girth, is_accessible, parallel_aisles, storage_count, travel_stats,
)

SMALL = {"square": [(3, 3), (4, 3)], "hex": [(3, 4), (4, 3)], "tri": [(4, 3), (3, 4)]}


# ---- lattices ----------------------------------------------------------------------------
@pytest.mark.parametrize("name", LATTICES)
def test_torus_is_regular_and_symmetric(name):
    f = Floor(name, 6, 6, torus=True)
    for c in range(f.n):
        assert len(f.nbrs[c]) == f.degree
        assert all(c in f.nbrs[d] for d in f.nbrs[c])


@pytest.mark.parametrize("name,degree,common,k", [("square", 4, 0, 2), ("hex", 6, 2, 2), ("tri", 3, 0, 1)])
def test_degree_common_neighbours_and_branching(name, degree, common, k):
    f = Floor(name, 6, 6, torus=True)
    assert f.degree == degree and f.common == common and f.branching == k


@pytest.mark.parametrize("name", LATTICES)
def test_cells_have_unit_area_and_unit_density(name):
    """Equal-area normalisation: in a large region the number of cell centres per unit area is 1."""
    f = Floor(name, 40, 40)
    xs, ys = f.pos[:, 0], f.pos[:, 1]
    inner = (xs > 5.3) & (xs < 15.3) & (ys > 5.3) & (ys < 15.3)
    assert abs(inner.sum() / 100 - 1) < 0.08


# ---- W1: storage density -------------------------------------------------------------------
@pytest.mark.parametrize("name", LATTICES)
def test_w1_bound_holds_for_every_accessible_layout_on_small_floors(name):
    for w, h in SMALL[name]:
        f = Floor(name, w, h)
        best = 0
        for bits in product((False, True), repeat=f.n):
            aisle = np.array(bits)
            if aisle.any() and is_accessible(f, aisle):
                s = storage_count(aisle)
                assert s <= density_bound(f, int(aisle.sum()))
                best = max(best, s)
        assert best > 0


@pytest.mark.parametrize("name", LATTICES)
def test_parallel_aisles_are_accessible_and_approach_the_bound(name):
    f = Floor(name, 30, 31)
    aisle = parallel_aisles(f, spacing=f.branching + 1)
    assert is_accessible(f, aisle)
    frac = storage_count(aisle) / f.n
    assert frac >= f.branching / (f.branching + 1) - 0.06


# ---- W2: travel --------------------------------------------------------------------------
@pytest.mark.parametrize("name,ratio", [("square", 4 / pi), ("hex", 2 * sqrt(3) / pi), ("tri", 4 / pi)])
def test_w2_open_floor_detour_factor(name, ratio):
    f = Floor(name, 60, 60)
    stats = travel_stats(f, np.ones(f.n, bool), dock=f.centre(), samples=None)
    assert abs(stats["detour"] - ratio) < 0.05


# ---- W3: one-way aisles and gridlock --------------------------------------------------------
def test_w3_two_way_single_lane_has_girth_two_and_a_one_way_ring_its_length():
    f = Floor("square", 5, 3)
    ring = [f.index(x, y) for x, y in [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (4, 2), (3, 2),
                                         (2, 2), (1, 2), (0, 2), (0, 1)]]
    two_way = {(a, b) for a, b in zip(ring, ring[1:] + ring[:1])}
    two_way |= {(b, a) for a, b in two_way}
    assert directed_girth(two_way) == 2
    one_way = {(a, b) for a, b in zip(ring, ring[1:] + ring[:1])}
    assert directed_girth(one_way) == len(ring)


# ---- exact optimum agrees with exhaustive search ------------------------------------------
@pytest.mark.parametrize("name", LATTICES)
def test_cp_sat_maximum_equals_exhaustive_maximum(name):
    pytest.importorskip("ortools")
    from warehouse.optimize import max_storage
    for w, h in SMALL[name]:
        f = Floor(name, w, h)
        best = max(storage_count(np.array(bits)) for bits in product((False, True), repeat=f.n)
                   if any(bits) and is_accessible(f, np.array(bits)))
        result = max_storage(f, seconds=20)
        assert result["optimal"] and result["storage"] == best and is_accessible(f, result["aisle"])
