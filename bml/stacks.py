"""Variable against single stack height, with offload stacks (`formal/lean/BML/FleetStacks.lean`).

Three designs on one layout with the same mean height `H`:
  single    κ ≡ H
  variable  κ = h, heights varying by position
  offload   κ = h + b, with b(c) = max(0, H − h(c)): a vertical stack absorbs each shortfall

The deadlock threshold is the least total height of a cycle (`Layout.cap`). Lean proves:
  single = H·girth (stackGirth_uniform); offload ≥ single (stackGirth_absorb);
  any cycle loses at most its shortfall Σ(H − h) (cycle_deficit).
Gated runs at full admissible load measure what each threshold buys.
"""
from __future__ import annotations

import random

from bml.fleet import Fleet, Layout, with_heights


def designs(layout: Layout, H: int, spread: int, seed: int) -> dict[str, Layout]:
    rng = random.Random(seed)
    h = {c: max(1, H + rng.randint(-spread, spread)) for c in layout.cells}
    b = {c: max(0, H - h[c]) for c in layout.cells}
    return {
        "single": with_heights(layout, {c: H for c in layout.cells}),
        "variable": with_heights(layout, h),
        "offload": with_heights(layout, {c: h[c] + b[c] for c in layout.cells}),
    }


def threshold(layout: Layout) -> int:
    """Least cycle capacity over the cyclic zones; the layouts used here have one."""
    big = sum(layout.kappa(c) for c in layout.cells) + 1
    return min(c for c in layout.cap.values() if c < big)


def closed_run(layout: Layout, units: int, steps: int, seed: int) -> dict:
    """A closed system of `units` units, each re-tasked with a fresh goal on arrival, so the
    population stays at `units`. Below the threshold Lean's stall lemma applies at every state;
    the run checks it and measures completions per step and waits between moves."""
    rng = random.Random(seed)
    cells = list(layout.cells)
    fleet = Fleet(layout)
    slots = [c for c in cells for _ in range(layout.kappa(c))]
    for r, c in enumerate(rng.sample(slots, units)):
        fleet.pos[r], fleet.age[r] = c, 0
        fleet.goal[r] = rng.choice([g for g in cells if g != c and c in layout.dist_to(g)])
    done, stalls, waits, since = 0, 0, [], {r: 0 for r in fleet.pos}
    for _ in range(steps):
        for r, c in fleet.pos.items():
            if layout.dist_to(fleet.goal[r])[c] == 0:
                fleet.goal[r] = rng.choice([g for g in cells if g != c and c in layout.dist_to(g)])
                done += 1
        moved, _ = fleet.step()
        stalls += not moved
        for r in fleet.pos:
            if r in moved:
                waits.append(since[r]); since[r] = 0
            else:
                since[r] += 1
    waits.sort()
    return {"units": units, "completions_per_step": done / steps, "stalled_steps": stalls,
            "p99_wait": waits[int(0.99 * (len(waits) - 1))], "max_wait": waits[-1]}


def compare(layout: Layout, H: int, spread: int, seed: int, steps: int = 400) -> dict:
    """Each design at its own certified load, threshold − 1 units."""
    out = {}
    for name, d in designs(layout, H, spread, seed).items():
        g = threshold(d)
        out[name] = {"threshold": g, "slots": sum(d.kappa(c) for c in d.cells),
                     **closed_run(d, g - 1, steps, seed)}
    return out
