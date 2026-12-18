from collections import Counter

import numpy as np

import pytest

from warehouse.picking import _bfs, _bfs_avoiding, hex_floor, simulate, square_floor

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
    ("comb bays", lambda m=mode: square_floor("comb", 2, 20, 21, ports=4, sides=2, oneway=m, bays=6)),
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


H = lambda k: 3 * (2 * k + 1) + 1                 # ends in a bar row, so the top edge is clean
BAYS = {(k, mode): square_floor("comb", k, 26, H(k), ports=4, sides=2, oneway=mode, bays=8)
        for k in (1, 2, 4) for mode in ("", "loop")}
PLAIN = {(k, mode): square_floor("comb", k, 26, H(k), ports=4, sides=2, oneway=mode) for k, mode in BAYS}


def _bay_units(f):
    """Aisle units that are storage in the same comb without bays."""
    k = int(f.name.split("×")[1])
    plain = PLAIN[(k, "loop" if f.heading is not None else "")]
    return [int(u) for u in np.flatnonzero(f.aisle & ~plain.aisle)]


@pytest.mark.parametrize("key", BAYS)
def test_bays_are_three_wide_windows_beside_every_bar(key):
    k, mode = key
    f, plain = BAYS[key], PLAIN[key]
    bays = _bay_units(f)
    W = 26
    rows = {u // W for u in bays}
    assert rows == {y + 1 for y in range(0, H(k) - 1, 2 * k + 1)}          # one bay row above each bar but the top
    for y in rows:                                     # windows of 3 consecutive columns
        xs = sorted(u % W for u in bays if u // W == y)
        assert len(xs) % 3 == 0 and all(xs[i + 2] - xs[i] == 2 for i in range(0, len(xs), 3))
        assert all(f.aisle[u - W] for u in bays if u // W == y)           # beside a bar unit
    assert len(f.bins()) == len(plain.bins()) - len(bays)                  # each bay costs one bin


@pytest.mark.parametrize("k", (2, 4))
def test_lanes_behind_a_bay_are_dug_from_the_bay_and_one_shallower(k):
    f = BAYS[(k, "")]
    bays = set(_bay_units(f))
    behind = [(a, d) for _, a, d in f.bins() if a in bays]
    assert behind and max(d for _, d in behind) == k - 1


def test_a_robot_blocked_by_a_digger_detours_through_the_bay_for_two_extra_steps():
    f = BAYS[(4, "loop")]
    W, bays = 26, set(_bay_units(f))
    window = sorted(u for u in bays if u // W == 1)[:3]       # first window above the bottom bar
    mid = window[1] - W                                       # bar unit beside the middle of the window
    east = f.heading[mid][0] > 0
    before, after = (mid - 1, mid + 1) if east else (mid + 1, mid - 1)
    d, dB = _bfs(f, after), _bfs_avoiding(f, after, {mid})
    assert d[before] == 2 and dB[before] == 4


def test_bays_with_detours_help_deep_lanes_when_passing_is_cheap():
    """Simulation, not proof: on the 1×4 comb, where diggers block the aisle for up to 61 ticks,
    long bays plus detours beat the plain comb, in two-way aisles and in the one-way loop."""
    for mode in ("", "loop"):
        kw = dict(ports=8, sides=2, oneway=mode)
        f0, f1 = square_floor("comb", 4, **kw), square_floor("comb", 4, bays=12, bay_len=10, **kw)
        run = lambda f, det: simulate(f, 48, 3000, 500, 10, 0, slotting="abc", passing=2, detour=det)
        plain, bay = run(f0, False), run(f1, True)
        assert bay["throughput"] > 1.1 * plain["throughput"] and bay["detours"] > 0


def test_detours_change_nothing_without_a_short_way_round():
    f = square_floor("comb", 4, ports=8, sides=2, oneway="loop")
    run = lambda det: simulate(f, 32, 1500, 300, 10, 0, slotting="abc", detour=det)
    assert run(True)["throughput"] == run(False)["throughput"]


@pytest.mark.parametrize("k", (1, 2, 4))
@pytest.mark.parametrize("bays", (0, 6, 8, 12))
def test_full_size_loop_floors_with_bays_are_strongly_connected(k, bays):
    f = square_floor("comb", k, ports=8, sides=2, oneway="loop", bays=bays)
    aisle = set(np.flatnonzero(f.aisle))
    assert _reach_from(f, f.ports[0]) >= aisle and all(_bfs(f, f.ports[0])[u] < 1 << 29 for u in aisle)
    W = 40
    assert not any(f.aisle[u] and u % W in (1, W - 2) and not f.aisle[u - W] and f.aisle[u + 1 if u % W == 1 else u - 1]
                   for u in _bay_units_of(f, k))           # no bay touches a cross aisle


def _bay_units_of(f, k):
    plain = square_floor("comb", k, ports=8, sides=2, oneway="loop")
    return [int(u) for u in np.flatnonzero(f.aisle & ~plain.aisle)]


PERIM = {(k, bays): square_floor("comb", k, ports=8, sides=2, oneway="perimeter", bays=bays, bay_len=10)
         for k in (1, 2, 4) for bays in (0, 12)}


@pytest.mark.parametrize("key", PERIM)
def test_perimeter_loop_is_strongly_connected_and_has_no_two_way_unit(key):
    f = PERIM[key]
    aisle = set(np.flatnonzero(f.aisle))
    assert _reach_from(f, f.ports[0]) >= aisle and all(_bfs(f, f.ports[0])[u] < 1 << 29 for u in aisle)
    assert all(np.any(f.heading[u]) for u in aisle)           # every aisle unit is one-way


@pytest.mark.parametrize("k", (1, 2, 4))
def test_perimeter_loop_circulates_round_the_edge(k):
    f, W, H = PERIM[(k, 0)], 40, 40
    assert all(tuple(f.heading[y * W]) == (0, 1) for y in range(H))               # left edge north
    assert all(tuple(f.heading[y * W + W - 1]) == (0, -1) for y in range(H))      # right edge south
    assert all(tuple(f.heading[(H - 1) * W + x]) == (1, 0) for x in range(1, W - 1))   # top edge east
    assert all(tuple(f.heading[x]) == (-1, 0) for x in range(1, W - 1))           # bottom edge west


@pytest.mark.parametrize("k", (1, 2, 4))
def test_perimeter_loop_never_meets_head_on(k):
    run = lambda p: simulate(PERIM[(k, 0)], 48, 2000, 300, 10, 0, slotting="abc", passing=p)
    a, b = run(2), run(30)
    assert a["swaps"] == b["swaps"] == 0 and a["throughput"] == b["throughput"]


HEX_PERIM = {H: hex_floor(38, H, ports=8, sides=2, oneway="perimeter") for H in (43, 41)}   # 41: top row not an aisle row


@pytest.mark.parametrize("H", HEX_PERIM)
def test_hex_perimeter_loop_is_strongly_connected_and_has_no_two_way_unit(H):
    f = HEX_PERIM[H]
    aisle = set(np.flatnonzero(f.aisle))
    assert _reach_from(f, f.ports[0]) >= aisle and all(_bfs(f, f.ports[0])[u] < 1 << 29 for u in aisle)
    assert all(np.any(f.heading[u]) for u in aisle)


@pytest.mark.parametrize("H", HEX_PERIM)
def test_hex_perimeter_loop_circulates_round_the_edge(H):
    f, W = HEX_PERIM[H], 38
    assert all(tuple(f.heading[r * W]) == (0, 1) and tuple(f.heading[r * W + W - 1]) == (0, -1) for r in range(H))
    assert all(tuple(f.heading[(H - 1) * W + q]) == (1, 0) for q in range(1, W - 1))
    assert all(tuple(f.heading[q]) == (-1, 0) for q in range(1, W - 1))


def test_hex_perimeter_loop_never_meets_head_on():
    run = lambda p: simulate(HEX_PERIM[43], 48, 2000, 300, 10, 0, slotting="abc", passing=p)
    a, b = run(2), run(30)
    assert a["swaps"] == b["swaps"] == 0 and a["throughput"] == b["throughput"]


from warehouse.picking import hex_stack_grid  # noqa: E402

STACKS = {H: hex_stack_grid(20, 17, stack=H, ports=4) for H in (1, 4)}


def test_stack_grid_lanes_are_one_way_and_strongly_connected():
    f = STACKS[4]
    cells = set(range(f.n))
    for p in f.ports:
        assert _reach_from(f, p) == cells and all(_bfs(f, p)[u] < 1 << 29 for u in cells)
    assert all(len(f.succ[u]) <= 3 or u in f.ring_cells for u in cells)      # one lane per axis inside
    assert not any(u in f.succ[v] for u in cells for v in f.succ[u])          # no pair linked both ways


def test_stack_grid_lines_alternate_along_each_axis():
    f = STACKS[1]
    dirs = {tuple(np.round(f.pos[v] - f.pos[u], 6)) for u in range(f.n) if u not in f.ring_cells
            for v in f.succ[u] if v not in f.ring_cells}
    assert len(dirs) == 6                                                     # all six directions occur


def test_stack_grid_stores_a_stack_in_every_cell_but_the_ports():
    f = STACKS[4]
    b = f.bins()
    assert len(b) == (f.n - len(f.ports)) * 4
    assert {d for _, _, d in b} == {1, 2, 3, 4}
    assert all(a not in f.ports for _, a, _ in b)


def test_stack_grid_robots_never_meet_head_on_and_take_legal_steps():
    r = simulate(STACKS[4], 20, 1500, 300, 10, 0, slotting="abc", passing=30, record=1500, detour=True)
    assert r["swaps"] == 0 and r["throughput"] > 0
    for a, b in zip(r["frames"], r["frames"][1:]):
        for u, v in zip(a, b):
            assert u == v or v in STACKS[4].succ[u]


def test_deeper_stacks_cost_digging_time():
    run = lambda H: simulate(hex_stack_grid(20, 17, stack=H, ports=4), 12, 2000, 300, 10, 0, slotting="random")["throughput"]
    assert run(1) > run(8)


from warehouse.picking import dig_time, simulate_reserved  # noqa: E402


def test_dig_time_adds_lifting_through_the_stack():
    assert [dig_time(d, 10) for d in (1, 2, 5)] == [0, 20, 80]                # lanes: no lift
    assert dig_time(3, 10, lift=1) == 2 * 10 * 2 + 2 * 9                       # 2h(d − 1) + 2λd²


def test_lift_time_slows_deep_stacks_and_pushes_fast_movers_to_the_top():
    f = hex_stack_grid(20, 17, stack=8, ports=4)
    run = lambda lam: simulate(f, 12, 2000, 300, 10, 0, slotting="abc", lift=lam, detour=True)["throughput"]
    assert run(0) > run(2)
    from warehouse.picking import slot
    b = f.bins()
    depth = np.array([d for _, _, d in b])
    a0, a2 = (slot(f, b, "abc", 10, np.random.default_rng(0), lift=lam) == 0 for lam in (0, 4))
    assert depth[a2].mean() <= depth[a0].mean()


DENSE = hex_stack_grid(12, 10, stack=2, ports=4)


def test_without_any_escape_a_dense_fleet_gridlocks():
    r = simulate(DENSE, 40, 3000, 500, 10, 0, slotting="abc", fallback=None)
    assert r["late_picks"] == 0


@pytest.mark.parametrize("robots", (8, 40))
def test_reservations_keep_robots_apart_on_legal_moves_and_never_gridlock(robots):
    r = simulate_reserved(DENSE, robots, 3000, 500, 10, 0, slotting="abc", record=3000)
    assert r["late_picks"] > 0
    ports = set(DENSE.ports)
    for a, b in zip(r["frames"], r["frames"][1:]):
        on = [u for u in b if u not in ports]
        assert len(on) == len(set(on))                                        # never two robots in a cell
        for u, v in zip(a, b):
            assert u == v or v in DENSE.succ[u]                               # wait or one legal step
        swapped = {(u, v) for u, v in zip(a, b) if u != v}
        assert not any((v, u) in swapped for u, v in swapped)                 # no head-on swaps


def test_reservations_work_on_two_way_aisle_floors_too():
    f = square_floor("comb", 2, 20, 21, ports=4, sides=2)
    r = simulate_reserved(f, 16, 2000, 300, 10, 0, slotting="abc", record=2000)
    assert r["late_picks"] > 0
    ports = set(f.ports)                                   # a port holds any number: passing there is fine
    for a, b in zip(r["frames"], r["frames"][1:]):
        swapped = {(u, v) for u, v in zip(a, b) if u != v and u not in ports and v not in ports}
        assert not any((v, u) in swapped for u, v in swapped)


def test_reserved_simulation_is_deterministic():
    run = lambda: simulate_reserved(DENSE, 10, 800, 100, 10, 3, slotting="abc")["throughput"]
    assert run() == run() > 0


from warehouse.picking import square_stack_grid  # noqa: E402

GRIDS = {"hex": hex_stack_grid(20, 17, stack=2, ports=4),
         "square": square_stack_grid(20, 17, stack=2, ports=4)}


@pytest.mark.parametrize("kind", sorted(GRIDS))
def test_both_stack_grids_are_one_way_strongly_connected_and_full(kind):
    f = GRIDS[kind]
    cells = set(range(f.n))
    for p in f.ports:
        assert _reach_from(f, p) == cells
    assert not any(u in f.succ[v] for u in cells for v in f.succ[u])
    assert len(f.bins()) == (f.n - len(f.ports)) * 2


def test_square_stack_grid_lanes_point_four_ways():
    f = GRIDS["square"]
    dirs = {tuple(np.round(f.pos[v] - f.pos[u], 6)) for u in range(f.n) if u not in f.ring_cells
            for v in f.succ[u] if v not in f.ring_cells}
    assert len(dirs) == 4


@pytest.mark.parametrize("make", [hex_stack_grid, square_stack_grid])
def test_open_lanes_are_two_way_everywhere(make):
    f = make(12, 10, stack=1, ports=4, lanes="open")
    assert all(u in f.succ[v] for u in range(f.n) for v in f.succ[u])


def test_rack_levels_multiply_bins_and_climb_linearly_without_digging():
    from dataclasses import replace
    f = square_floor("comb", 1, ports=4)
    tall = replace(f, levels=3)
    flat, s = f.bins(), tall.slots()
    assert len(s) == 3 * len(flat) and {h for *_, h in s} == {1, 2, 3}
    assert {d for _, _, d, _ in s} == {d for _, _, d in flat} == {1}          # single depth: no digging
    assert dig_time(1, 10, 2, 3) == 12 and dig_time(3, 10, 2) == 2 * 10 * 2 + 2 * 2 * 9


def test_stack_slots_climb_depth_squared():
    assert all(c == d * d for _, _, d, c in STACKS[4].slots())


def test_search_budget_is_inert_when_large_and_reports_search_size():
    from warehouse.picking import simulate_reserved
    f = hex_stack_grid(12, 10, stack=4, ports=4, lanes="open")
    run = lambda **kw: simulate_reserved(f, 8, 400, 100, 10, 0, slotting="abc", lift=2, **kw)
    stats = {}
    free = run(stats=stats)
    assert run(budget=stats["max_popped"])["throughput"] == free["throughput"]
    assert run(budget=1)["throughput"] == 0                      # no trip can be booked in one pop


def _store(f, lift=2):
    from warehouse.picking import IndexedStore, ABC
    return IndexedStore(f, 10, ABC, lift, np.random.default_rng(0))


def test_indexed_store_keeps_every_bin_and_stack_heights():
    from warehouse.picking import SPARE
    f = hex_stack_grid(12, 10, stack=4, ports=4, lanes="open")
    st = _store(f)
    n = st.bins
    assert n == len(f.slots()) - round(SPARE * len(f.slots()))
    for _ in range(300):
        st.draw()
        assert sorted(b for w in st.stacks.values() for b in w) == sorted(st.where)
        assert all(len(w) <= 4 for w in st.stacks.values()) and st.bins == n
        assert all(b in st.stacks[c] for b, c in st.where.items())


def test_indexed_store_returns_the_picked_bin_on_top_near_a_port_and_digs_once():
    from warehouse.picking import dig_time
    f = hex_stack_grid(12, 10, stack=4, ports=4, lanes="open")
    st = _store(f)
    rng = np.random.default_rng(1)
    for _ in range(50):
        b = int(rng.choice(sorted(st.where)))
        c = st.where[b]
        d = len(st.stacks[c]) - st.stacks[c].index(b)
        st.members = [[b]] + [[b]] * 2                       # force this bin
        acc, ticks = st.draw()
        r = st.where[b]
        assert acc == c and st.stacks[r][-1] == b
        assert st.home[r] == min(st.home[v] for v, w in st.stacks.items() if len(w) < 4 or v == r)
        assert ticks <= 1 + dig_time(d, 10, 2)                 # never dearer than static


def test_indexed_racks_move_picked_bins_to_the_cheapest_free_slot():
    from dataclasses import replace
    st = _store(replace(square_floor("comb", 1, ports=4), levels=3))
    n, spare = st.bins, len(st.free)
    for _ in range(300):
        st.draw()
        used = set(st.where.values())
        assert len(used) == n and not used & {s for _, s in st.free} and len(st.free) == spare


TIME = ("drive", "dig", "wait", "port")


def _time(f, n=12, ticks=500, warmup=100, record=0, **kw):
    s = {}
    simulate_reserved(f, n, ticks, warmup, 10, 0, slotting="abc", lift=2, record=record, stats=s, **kw)
    return s


@pytest.mark.parametrize("stack", [1, 4])
def test_robot_time_accounts_for_every_robot_tick(stack):
    s = _time(square_stack_grid(20, 17, stack=stack, ports=4))
    assert set(s["time"]) == set(TIME)
    assert sum(s["time"].values()) == 12 * (500 - 100)


def test_one_high_stacks_dig_only_to_lift():
    t1 = _time(square_stack_grid(20, 17, stack=1, ports=4))["time"]
    t4 = _time(square_stack_grid(20, 17, stack=4, ports=4))["time"]
    assert t4["dig"] / sum(t4.values()) > t1["dig"] / sum(t1.values())


def test_recorded_states_match_recorded_frames():
    s = _time(square_stack_grid(20, 17, stack=2, ports=4), record=50)
    assert len(s["states"]) == 50 and all(len(r) == 12 and set(r) <= set("rdwp") for r in s["states"])
