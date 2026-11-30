# Theorem W: bounded waiting on cyclic graphs

**Research note, 30 November 2026.** This closes the open step of the
[fleet proposal](2026-11-30-proposal-verified-bounded-wait-fleets.md) for one fleet kernel. The
[R2 shared-work argument](2026-11-27-r2-amortized-work.md) "does not extend to cycles simply by
choosing a rank witness", and its Lean instance leaves `BlockProgress` as a premise. Both gaps
are closed here, in [`BML/FleetWait.lean`](../../formal/lean/BML/FleetWait.lean). All the
theorems below are kernel-checked; the axiom audit allows only `propext`, `Quot.sound` and
`Classical.choice`. No novelty claim is made.

## 1. Kernel

- A finite directed graph `adj` on `Fin cells`. **Cycles are allowed.**
- Tags `Fin cars`, each off the grid or at one cell. Each tag `r` has a goal distance
  `dist r` with **descent**: every cell at positive distance has a neighbour strictly closer.
- A step reads vacancy at its start (CLASSIC). Each tag does one of four things:
  - stays;
  - hops to a vacant neighbour that decreases its own distance;
  - exits at distance 0;
  - is admitted to a vacant cell at distance `≤ D`.

  Positions stay exclusive. **Work conservation:** if some tag can act, some tag hops or
  exits.

## 2. The two gaps and how they close

**Work on cycles (`tag_work`, `step_work`).** The potential is `Φ = Σ_r (dist_r(pos_r) + 1)`
over tags on the grid. It is indexed by robot, not by cell, so it needs no global height. On a
cycle, two robots may need opposite "downhill" directions, and every hop or exit still spends at
least one unit. Admissions inject at most `D + 1`. This gives a `TrafficWork.Ledger` with
admission cost `D + 1`.

**Progress (`some_canAct`, `noStall_of_girth`, `Run.blockProgress`).** A nonempty fleet always
has a tag that can act under either of two conditions:

- (a) **Rank certificate.** Occupied cells admit a rank that increases along every graph edge
  between them; equivalently, the occupied subgraph is acyclic. `checkRank` decides this on a
  recorded state and is proved sound.
- (b) **Girth cap.** The population is below `g`, and every closed walk of the graph has length
  at least `g`.

*Proof idea:* if nobody can act, every robot is off its goal and every descending option is
occupied. Following each robot to the occupant of its option never ends. Under (a) the ranks
increase without bound. Under (b) the pigeonhole on at most `population` robots
(`BML.FiniteCycle.orbit_prefix_repeats`) closes a walk shorter than `g`.

With work conservation, every step from a nonempty state records an event. That is
`BlockProgress` with block length `Q = 1`, now derived from (a) or (b) rather than assumed.

## 3. Theorem W

> **`fleet_wait`.** Assume every state of the run satisfies (a) or (b), every step is legal
> and work-conserving, and at most `quota` admissions occur in the window. Then a robot present
> at cell `c` at time `start` hops or exits within
> `Φ(start) − (dist(c) + 1) + (D + 2)·quota + 1` steps.

Two corollaries:

- **`fleet_wait_closed`** (no admissions): the bound is `Φ(start) − dist(c)`.
- **`fleet_wait_gated`**: suppose the admission gate keeps `population + admissions < g` on
  every step. Then (b) holds forever (`population_step`, `Run.capped`): hops and exits never
  raise the population. The bound follows with **no per-state certificate**. The gate is a
  single counter, and it is the Kundu–Akyildiz cycle-capacity condition applied as an
  admission rule.

**`exists_step`.** From any exclusive state in which some tag can act, letting that tag act
alone is an accepted, work-conserving step. So the `Step` premise is always satisfiable.
Oldest-first claim resolution is one parallel scheduler that meets it.

## 4. Reference kernel and checks

[`bml/fleet.py`](../../bml/fleet.py) runs robots on the one-way `W×H` torus (BML's east and north
arcs, girth `min(W, H)`). It uses oldest-first claims and a gate that admits only while
`population + admitted < g`. [`tests/test_fleet.py`](../../tests/test_fleet.py) covers:

- **Theorem W's deadline:** checked for every robot at every time on 100 gated random runs
  over five shapes, with the remaining admissions used as the quota.
- **The gate:** the population stays below the girth, and no nonempty step is idle.
- **The cap is necessary:** `g` robots filling a closed walk, each wanting the next cell, do
  not move.
- **Cycles:** on a ring, robots that must wrap the cycle still lower `Φ` each step.

Writing the tests exposed an off-by-one in the first reference gate: it admitted while
`population + admitted < g` *before* counting the new robot. Lean's `Gated` statement fixed
the correct form.

Observed tightness, from 40 runs of 300 steps each:

| torus | max observed wait | mean wait | max (wait+1)/bound |
|---|---|---|---|
| 6×6 | 3 | 0.03 | 1.000 |
| 9×9 | 2 | 0.02 | 1.000 |
| 12×12 | 3 | 0.02 | 1.000 |

All 38 attaining instances are a lone robot with no admissions left: the bound is 1 and the
robot moves at once. Every other wait is far below the bound. The theorem is a worst-case
guarantee, not a performance prediction.

## 5. Scope and what remains

- **Conservative cap.** A global population below the girth is safe but low:
  `min(W, H) − 1` robots on a `W×H` one-way torus. The certificate form (a) is weaker and
  allows any acyclic occupancy. It needs a controller that preserves acyclicity under moves
  as well as admissions, and **that controller is not yet proved.**
- **Per-component caps.** The per-component version of (b), one cap for each strongly
  connected component, requires gating moves across component boundaries. It is stated in the
  proposal and not formalized here.
- **Bidirectional grids have girth 2.** On them the cap allows a single robot, so the
  theorem applies to one-way aisle layouts.
- **Descending moves only.** A detour that increases distance is outside the kernel. R2's
  re-routing with arbitrary options is the case where the cell-height argument fails, and
  it stays open.
- **Remaining milestones.** The parallel oldest-first scheduler is implemented in Python and
  tested, but not proved in Lean. M5 (log certifier) and M6 (RHCR benchmark) remain open.
