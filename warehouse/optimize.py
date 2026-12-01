"""Exact maximum storage of an accessible layout, by CP-SAT (needs ``ortools``).

Variables: one aisle bit per cell. Every storage cell needs an aisle neighbour, and the aisle
cells are connected: a single-commodity flow from a root aisle cell delivers one unit to every
other aisle cell along aisle-to-aisle edges. On a torus the root is confined to ``roots``
(default: cell 0), which loses nothing by translation symmetry when ``roots`` holds one cell of
each orbit. With ``area`` the objective is the storage area rather than the storage count.

With ``links`` (per cell, the neighbours and the lattice offset of each step, as on a
``TorusFloor``) and ``wind`` (a lattice axis, 0 or 1), the aisle cells must also contain a closed
walk winding once around the torus along that axis: an integer circulation on aisle edges whose
lattice steps add up to that axis's torus side. The periodic repetition of such a layout is a family of
infinite aisle strips, which connectors every L periods join at a cost O(1/L) — so its storage
share is attained in the plane in the limit, unlike a torus layout whose aisles do not wrap.
"""
from __future__ import annotations

import numpy as np

from warehouse.lattice import Floor


def max_storage(f: Floor, root: int | None = None, seconds: float = 60.0, workers: int = 8,
                area: np.ndarray | None = None, roots: tuple[int, ...] | None = None, links=None,
                wind: int | None = None):
    from ortools.sat.python import cp_model

    m = cp_model.CpModel()
    a = [m.NewBoolVar(f"a{c}") for c in range(f.n)]
    for c in range(f.n):
        m.AddBoolOr([a[c]] + [a[d] for d in f.nbrs[c]])
    allowed = {root} if root is not None else set(roots or ((0,) if f.torus else range(f.n)))
    roots = [m.NewBoolVar(f"r{c}") for c in range(f.n)]
    for c in range(f.n):
        if c not in allowed:
            m.Add(roots[c] == 0)
    m.Add(sum(roots) == 1)
    for c in range(f.n):
        m.AddImplication(roots[c], a[c])
    flow = {}
    for c in range(f.n):
        for d in f.nbrs[c]:
            v = m.NewIntVar(0, f.n, f"f{c}_{d}")
            m.Add(v == 0).OnlyEnforceIf(a[c].Not())
            m.Add(v == 0).OnlyEnforceIf(a[d].Not())
            flow[c, d] = v
    total = sum(a)
    for c in range(f.n):
        inflow = sum(flow[d, c] for d in f.nbrs[c])
        outflow = sum(flow[c, d] for d in f.nbrs[c])
        # a non-root aisle cell absorbs one unit; the root emits |A| - 1
        supply = m.NewIntVar(-f.n, f.n, f"s{c}")
        m.Add(supply == total - 1).OnlyEnforceIf(roots[c])
        m.Add(supply == -1).OnlyEnforceIf([roots[c].Not(), a[c]])
        m.Add(supply == 0).OnlyEnforceIf(a[c].Not())
        m.Add(outflow - inflow == supply)
    if wind is not None:
        circ = {}
        for c in range(f.n):
            for d, o in links[c]:
                v = m.NewIntVar(0, f.n, f"w{c}_{d}_{o}")
                m.Add(v == 0).OnlyEnforceIf(a[c].Not())
                m.Add(v == 0).OnlyEnforceIf(a[d].Not())
                circ[c, d, o] = v
        for c in range(f.n):
            m.Add(sum(circ[c, d, o] for d, o in links[c])
                  == sum(circ[d, c, (-o[0], -o[1])] for d, o in links[c]))
        # the lattice steps of a closed walk add up to side × its winding
        m.Add(sum(o[wind] * v for (_, _, o), v in circ.items()) == f.sides[wind])
    weight = np.ones(f.n, dtype=int) if area is None else np.round(1e4 * np.asarray(area)).astype(int)
    m.Maximize(sum(int(weight[c]) * (1 - a[c]) for c in range(f.n)))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_workers = workers
    status = solver.Solve(m)
    aisle = np.array([bool(solver.Value(v)) for v in a])
    total_weight = int(weight.sum())
    return {"storage": f.n - int(aisle.sum()), "aisle": aisle, "optimal": status == cp_model.OPTIMAL,
            "share": float(weight[~aisle].sum()) / total_weight,
            "share_bound": float(solver.BestObjectiveBound()) / total_weight}


def lp_bound(g, depth: int = 2, n: int = 8) -> float:
    """Theorem W6: an upper bound on the storage area share of accessible layouts on large patches
    of the periodic graph ``g`` (needs ``ortools``), as the optimum of a linear program in orbit
    frequencies. Take a breadth-first aisle tree; per period, let y_j be the share of cells of
    type j that are aisle and x_e the share of instances of the directed edge orbit e = (i → j)
    along which a j-cell has its parent. Then, up to boundary terms,

        Σ_e→j x_e = y_j,  x_e + x_ē ≤ min(y_i, y_j)          (one parent each; a tree edge joins
                                                             two aisle cells, in one direction)
        1 − y_j ≤ Σ_{j–i} y_i                                (every storage cell touches an aisle)
        Σ_{e on C} (x_e + x_ē) ≤ Σ_{c∈C} y_c − y_c₀           (a forest uses ≤ |C ∩ A| − 1 edges of
                                                             the cycle C of cells around a vertex)
        Σ_j a_j (1 − y_j) ≤ Σ_e x_e κ_e                      (the W5 charge)

    with κ_{i→j} = a(N(j) ∖ N[i]) − a_j: every cell lies in N[root] or in N(v) ∖ N[parent v] for
    some aisle v, and the aisle cells themselves are subtracted.

    With ``depth=d`` the charge runs over directed tree paths of d edges ending at j instead
    (variables z on path orbits; a path's share is at most its prefix's and the shares of its
    one-step extensions sum to its own), and κ = a(N(j) ∖ ⋃ N[ancestors on the path]) − a_j: a
    cell touching an ancestor above j's parent is never charged to j, since a storage cell goes
    to the first aisle cell it touches, and an aisle child of j touching that ancestor would sit
    higher in the tree. Depth 2 closes the prismatic pentagon at 2/3; depth 3 adds nothing on
    these tilings."""
    from ortools.linear_solver import pywraplp

    f, k = g.torus(n), g.k
    cell = lambda j, o: ((o[0] % n) * n + o[1] % n) * k + j
    neg = lambda o: (-o[0], -o[1])
    reach = lambda j, *others: round(float(
        sum(f.area[w] for w in f.nbr_sets[j].difference(*(f.nbr_sets[c] | {c} for c in others)))
        - f.area[j % k]), 9)
    s = pywraplp.Solver.CreateSolver("GLOP")
    y = [s.NumVar(0, 1, f"y{j}") for j in range(k)]
    x = {e: s.NumVar(0, 1, str(e)) for e in g.edges}
    for j in range(k):
        s.Add(sum(x[e] for e in g.edges if e[1] == j) == y[j])
        s.Add(1 - y[j] <= sum(y[i] for i, jj, _ in g.edges if jj == j))
    for i, j, o in g.edges:
        s.Add(x[i, j, o] + x[j, i, neg(o)] <= y[i])
    for cyc in g.cycles:          # a forest uses at most |C ∩ A| − 1 edges of a cycle C of cells
        used = sum(x[c, d, (od[0] - oc[0], od[1] - oc[1])] + x[d, c, (oc[0] - od[0], oc[1] - od[1])]
                   for (c, oc), (d, od) in zip(cyc, cyc[1:] + cyc[:1]))
        for c0, _ in cyc:
            s.Add(used <= sum(y[c] for c, _ in cyc) - y[c0])
    # z[path] for directed tree paths (edge orbits e1, …, e_d ending at a cell in lattice cell 0):
    # the share of such paths; level 1 is x. A path's charge excludes N[·] of all its ancestors.
    def cells(path):                     # torus cells along the path, last one in lattice cell 0
        off, out = (0, 0), [path[-1][1]]
        for i, j, o in reversed(path):
            off = (off[0] - o[0], off[1] - o[1])
            out.append(cell(i, off))
        return out                        # [v, parent, grandparent, …]

    z = {(e,): x[e] for e in g.edges}
    for level in range(2, depth + 1):
        deeper = {}
        for path in z:
            for h, i, p in g.edges:
                if i == path[0][0] and len(set(cells(((h, i, p),) + path))) == level + 1:
                    v = s.NumVar(0, 1, f"z{level}_{len(deeper)}")
                    s.Add(v <= z[((h, i, p),) + path[:-1]] if level > 2 else v <= x[h, i, p])
                    deeper[((h, i, p),) + path] = v
        for path, v in z.items():
            s.Add(sum(w for q, w in deeper.items() if q[1:] == path) == v)
        z = deeper
    charge = sum(v * reach(*cells(path)) for path, v in z.items())
    a = [float(v) for v in g.area]
    s.Add(sum(a[j] * (1 - y[j]) for j in range(k)) <= charge)
    s.Maximize(sum(a[j] * (1 - y[j]) for j in range(k)))
    assert s.Solve() == pywraplp.Solver.OPTIMAL
    return s.Objective().Value() / sum(a)
