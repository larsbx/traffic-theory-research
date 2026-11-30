# Stack heights: variable against single, and offload stacks

**Research note, 30 November 2026.** This note extends
[Theorem W](2026-11-30-fleet-wait-theorem.md) from unit-capacity cells to aisle positions
that are vertical stacks. The Lean statements are in
[`BML/FleetStacks.lean`](../../formal/lean/BML/FleetStacks.lean) and pass the axiom audit
(`propext`, `Quot.sound`, `Classical.choice`). The measurements come from
[`bml/stacks.py`](../../bml/stacks.py), with checks in
[`tests/test_stacks.py`](../../tests/test_stacks.py). No novelty claim is made.

## 1. Model

Position `c` holds up to `κ(c)` units, its stack height. A unit may hop to a descending
neighbour whose stack has room at the start of the step (CLASSIC), and every stack respects
its height after the step. The three designs compared share a mean height `H`:

| design | heights |
|---|---|
| single | `κ ≡ H` |
| variable | `κ = h`, varying by position |
| offload | `κ = h + b`: a vertical offload stack of height `b(c)` beside position `c` |

## 2. Theorems (Lean)

**Threshold.** `StackGirth F κ g` says that every simple cycle has total height
`Σ_{c∈C} κ(c) ≥ g`. With `κ ≡ 1` this is the ordinary girth.

| theorem | statement |
|---|---|
| `noStall_of_stackGirth` | If every height is at least 1 and the population is below `g`, some unit can act. Proof: a blocked unit points to a *full* descending position, and a full position holds at least one unit, so the chain continues. A minimal repetition gap (`exists_minimum_le`) makes the chain a **simple** cycle of full positions. Its units, at least `Σ κ` over it, are at most the population (`sum_occ_le_population`, a counting lemma over distinct positions). This is Kundu–Akyildiz with node capacities. |
| `fleet_wait_stacked` | Theorem W for stacked layouts under the admission gate: every present unit moves within `Φ − (dist+1) + (D+2)·quota + 1` steps. It reuses the kernel-independent `WorkRun.wait`, now factored out of `FleetWait`. |
| `stackGirth_mono` | Raising any stack never lowers the threshold. |
| `stackGirth_uniform` | A single height `H` on a layout whose simple cycles have at least `g₀` positions gives `H·g₀`. |
| `stackGirth_absorb` | **Offload absorbs the difference.** If `H ≤ h(c) + b(c)` everywhere, the variable-plus-offload design is at least as safe as the single height `H`. |
| `cycle_deficit` | Without offload, a cycle of `k` positions holds at least `H·k − Σ_C (H − h)`. So per-cycle offload `Σ_C b ≥ Σ_C (H − h)` restores the single-height threshold on that cycle. |

## 3. Analysis

Heights are `h(c) = max(1, H + U)`, with `U` uniform on `[−spread, spread]` (seed 7) and
`H = 3`. The offload is `b(c) = max(0, H − h(c))`. Each design runs as a **closed system at
its own certified load**, `threshold − 1` units, re-tasked with a fresh goal on arrival, for
400 steps.

| layout | spread | design | threshold | slots | units | completions/step | stalled steps | max wait |
|---|---|---|---|---|---|---|---|---|
| torus 6×6 | 1 | single | 18 | 108 | 17 | 3.18 | 0 | 2 |
| | | variable | 14 | 101 | 13 | 2.49 | 0 | 2 |
| | | offload | 18 | 119 | 17 | 3.29 | 0 | 2 |
| torus 6×6 | 2 | single | 18 | 108 | 17 | 3.18 | 0 | 2 |
| | | variable | **9** | 99 | 8 | **1.41** | 0 | 4 |
| | | offload | 18 | 131 | 17 | 3.27 | 0 | 2 |
| torus 8×8 | 2 | single | 24 | 192 | 23 | 3.16 | 0 | 2 |
| | | variable | 18 | 194 | 17 | 2.15 | 0 | 4 |
| | | offload | 25 | 240 | 24 | 3.32 | 0 | 2 |
| ring 16 | 2 | single | 48 | 48 | 47 | 0.085 | 0 | 46 |
| | | variable | 43 | 43 | 42 | 0.080 | 0 | 78 |
| | | offload | 57 | 57 | 56 | 0.095 | 0 | 78 |

What this shows:

1. **Variable heights cost capacity on layouts with many cycles, even at equal storage.**
   The threshold is the *least* cycle capacity, and some cycle routes through the low
   positions. On the 8×8 torus with spread 2, the variable design has *more* slots than
   single height (194 against 192), yet its threshold falls from 24 to 18 and its throughput
   from 3.16 to 2.15. On the 6×6 torus with spread 2, the threshold halves (18 to 9).
2. **Offload stacks absorb the difference exactly as proved.** `H ≤ h + b` restores at least
   the single-height threshold (`stackGirth_absorb`), and throughput with it. The cost is the
   total shortfall `Σ (H − h)⁺`: 18 to 32 extra slots on the 6×6 torus, about a sixth to a
   third more. The cycle deficit theorem shows the offload is only *needed* on
   least-capacity cycles, so a cheaper placement exists. Optimizing it is a covering problem
   over cycles and is not done here.
3. **On a single loop only the total height matters.** There is one cycle, so the threshold
   is `Σ κ`. Variable heights change it only through their total, and offload simply adds
   slots.
4. **The threshold certifies liveness, not throughput.** Every run at `threshold − 1` is free
   of stalls, as the theorem guarantees. But a ring loaded to one free slot moves a single
   hole around: 0.085 completions per step and waits of 46 to 78 steps. The useful operating
   point lies well below the threshold. Theorem W's deadline bounds the worst case and is no
   performance model.

## 4. Scope

- **Global gate only.** The stacked theorem is the global-gate form; one zone covers the
  torus and the ring. Combining stacks with per-zone caps (`FleetZones`) is a direct
  composition but is not formalized.
- **The kernel.** Only units are modelled: stacks hold units waiting to move on. Retrieval
  times and digging (reaching a unit below others) are outside the kernel. A non-FIFO stack
  would add an ordering constraint that this proof does not address.
- **Tightness.** `cap(C)` units filling a least-capacity cycle, each heading for the next
  position, stall. This is checked in Python for rings of every height tested; Lean proves
  only the sufficiency direction.
