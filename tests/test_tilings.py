import json
from math import pi, sqrt
from pathlib import Path

import numpy as np
import pytest

from warehouse.layout import charge_bound, is_accessible
from warehouse.tilings import LAVES, archimedean, canonical

TILINGS = archimedean()


@pytest.mark.parametrize("name", TILINGS)
def test_every_vertex_has_the_named_configuration(name):
    t = TILINGS[name]
    want = canonical(tuple(int(x) for x in name.split(".")))
    assert {canonical(t.config(u)) for u in range(len(t.verts))} == {want}


@pytest.mark.parametrize("name", TILINGS)
def test_tiles_and_dual_cells_partition_the_period(name):
    t = TILINGS[name]
    cell = abs(np.linalg.det(t.lattice))
    g, d = t.tiles(), t.dual()
    assert g.area.sum() == pytest.approx(cell) and d.area.sum() == pytest.approx(cell)
    # Euler on the torus: V − E + F = 0 per period
    assert len(t.verts) - len(d.edges) // 2 + g.k == 0
    # tile degrees are the polygons' side counts; dual degrees are the vertex degrees
    assert sorted(g.degrees()) == sorted(f["sides"] for f in t.faces[0])
    assert set(d.degrees()) == {len(name.split("."))}


@pytest.mark.parametrize("name", TILINGS)
def test_adjacency_is_symmetric(name):
    for g in (TILINGS[name].tiles(), TILINGS[name].dual()):
        f = g.torus(4)
        assert all(c in f.nbr_sets[d] for c in range(f.n) for d in f.nbrs[c])
        assert all(c not in f.nbr_sets[c] for c in range(f.n))


def test_laves_duals_of_regular_tilings_are_regular():
    assert set(TILINGS["3.3.3.3.3.3"].dual().degrees()) == {6}
    assert set(TILINGS["6.6.6"].dual().degrees()) == {3}
    assert set(LAVES) == set(TILINGS)


def test_open_floor_detour_matches_w2():
    import importlib.util, pathlib
    path = pathlib.Path(__file__).resolve().parents[1] / "scripts/warehouse_tilings.py"
    spec = importlib.util.spec_from_file_location("warehouse_tilings", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    assert mod.detour(TILINGS["4.4.4.4"].tiles(), 1600) == pytest.approx(4 / pi, abs=0.01)
    assert mod.detour(TILINGS["6.6.6"].tiles(), 1600) == pytest.approx(2 * sqrt(3) / pi, abs=0.01)


def test_area_weighted_optimum_on_the_square_torus_is_two_thirds():
    pytest.importorskip("ortools")
    from warehouse.optimize import max_storage
    f = TILINGS["4.4.4.4"].tiles().torus(3)
    r = max_storage(f, seconds=30, workers=4, area=f.area, roots=(0,))
    assert r["optimal"] and is_accessible(f, r["aisle"])
    assert r["share"] == pytest.approx(2 / 3)


DATA = Path(__file__).resolve().parents[1] / "docs/research/data/2026-12-01-warehouse-tilings.json"
JOBS = {**{name: t.tiles() for name, t in TILINGS.items()},
        **{f"{LAVES[name]} [{name}]": t.dual() for name, t in TILINGS.items()}}


def rows():
    return json.loads(DATA.read_text()) if DATA.exists() else []


@pytest.mark.parametrize("row", rows(), ids=lambda r: r["tiling"])
def test_strip_certificates_are_valid_and_below_w5(row):
    g, cert = JOBS[row["tiling"]], row["lower"]
    f = g.torus(*cert["torus"])
    aisle = np.zeros(f.n, bool)
    aisle[cert["aisle"]] = True
    assert is_accessible(f, aisle) and f.winds(aisle, cert["axis"])
    share = f.area[~aisle].sum() / f.area.sum()
    assert share == pytest.approx(cert["share"], abs=1e-4)
    # W5 in finite form on this torus: area(V) ≤ max area(N[r]) + area(A) / ρ
    rho = 1 - charge_bound(f, f.area)
    root = max(f.area[c] + f.area[list(f.nbrs[c])].sum() for c in range(f.n))
    assert f.area.sum() <= root + f.area[aisle].sum() / rho + 1e-9
    plane = g.torus(4)
    assert row["w5"] == pytest.approx(charge_bound(plane, plane.area), abs=1e-4)
    assert cert["share"] <= row["lp"] + 1e-4 <= row["w5"] + 2e-4


@pytest.mark.parametrize("name, share", [("3.3.3.3.3.3", 1 / 2), ("4.4.4.4", 2 / 3), ("6.6.6", 2 / 3)])
def test_w6_is_exact_on_the_regular_tilings(name, share):
    pytest.importorskip("ortools")
    from warehouse.optimize import lp_bound
    assert lp_bound(TILINGS[name].tiles()) == pytest.approx(share, abs=1e-6)


@pytest.mark.parametrize("name, share", [("3.12.12", 1 / 3), ("3.3.3.4.4", 2 / 3)])
def test_w6_settles_triakis_triangles_and_house_pentagons(name, share):
    pytest.importorskip("ortools")
    from warehouse.optimize import lp_bound
    assert lp_bound(TILINGS[name].dual()) == pytest.approx(share, abs=1e-6)


def test_the_two_step_charge_is_what_closes_the_house_pentagon():
    pytest.importorskip("ortools")
    from warehouse.optimize import lp_bound
    assert lp_bound(TILINGS["3.3.3.4.4"].dual(), depth=1) == pytest.approx(5 / 7, abs=1e-6)
