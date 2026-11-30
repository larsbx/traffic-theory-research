"""Exact maximum storage of an accessible layout, by CP-SAT (needs ``ortools``).

Variables: one aisle bit per cell. Every storage cell needs an aisle neighbour, and the aisle
cells are connected: a single-commodity flow from a root aisle cell delivers one unit to every
other aisle cell along aisle-to-aisle edges. On a torus the root is fixed to cell 0, which loses
nothing by translation symmetry.
"""
from __future__ import annotations

import numpy as np

from warehouse.lattice import Floor


def max_storage(f: Floor, root: int | None = None, seconds: float = 60.0, workers: int = 8):
    from ortools.sat.python import cp_model

    m = cp_model.CpModel()
    a = [m.NewBoolVar(f"a{c}") for c in range(f.n)]
    for c in range(f.n):
        m.AddBoolOr([a[c]] + [a[d] for d in f.nbrs[c]])
    roots = [m.NewBoolVar(f"r{c}") for c in range(f.n)]
    if root is not None or f.torus:
        r = 0 if root is None else root
        for c in range(f.n):
            m.Add(roots[c] == (1 if c == r else 0))
    else:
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
    m.Maximize(f.n - total)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_workers = workers
    status = solver.Solve(m)
    aisle = np.array([bool(solver.Value(v)) for v in a])
    return {"storage": f.n - int(aisle.sum()), "aisle": aisle,
            "optimal": status == cp_model.OPTIMAL, "bound": int(f.n - solver.BestObjectiveBound() + 0) }
