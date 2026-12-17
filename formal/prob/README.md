# BML probability layer (Mathlib)

A separate Lake package for statements about the iid initial law, and for finite-state
facts that need a `Fintype` of configurations. It imports the
Mathlib-free CLASSIC kernel in [`../lean`](../lean/README.md) and uses Mathlib for finite sums
and products over ℚ. The kernel package does not depend on it.

- Lean `v4.34.1`, Mathlib pinned at `d13f23b723b8a846827a245b89c10fc7d3f11612`, the pin used by
  `formal/general` in [larsbx/finite-swarm-dynamics](https://github.com/larsbx/finite-swarm-dynamics).
- `BMLProb/Weight.lean`: `cellWeight`, `weight`, `prob`; product formula for cell-by-cell
  events, total weight one, monotonicity, union bound, disjoint unions and differences.
- `BMLProb/Thin.lean`: independence of columns, the weight of "a full north column and every
  north car in one", the lower bound `jamProb_lower_bound` (the thin-torus bound `L_W ≤ q_W`
  is `thin_lower_bound`), Theorem A's upper bound `jamProb_gap_upper_bound` (event form) and
  `jamProb_binomial_gap_upper_bound` (binomial tail plus the gap-condition weight), and the coarse closed-form upper bound `jamProb_upper_bound`.
- `BMLProb/Binomial.lean`: the east-car count is binomial; `prob_east_count_ge` gives
  `P(#east ≥ m)` as the binomial tail on `w h` cells.
- `BMLProb/Periodic.lean`: every orbit is eventually periodic within `3^(w h)` rounds, and
  `eventuallyJammed_iff_jam_at_horizon`: eventual gridlock is decided at round `3^(w h)`.
- `BMLProb/Chernoff.lean`: the exact Chernoff bound `prob_eastCount_ge` on the east-car count,
  `(1 - p/2 + pθ/2)^n / θ^k` for `θ ≥ 1`; on two rows `θ = (2-p)/p` gives `(p(2-p))^W`, and
  `thin_upper_bound_chernoff` is `q_W ≤ (p(2-p))^W + 1 - (1 - (p/2)²)^W` (B10.7, first step).
- `BMLProb/Renewal.lean`: renewal sums over words. For any predicate on gap words, the
  weight of the cyclic words with a plug and every gap good is
  `∑_{l=1}^{n+1} l · b_l · C_{n+1-l}` (`sum_cyc_renewal`). The proof splits linear words at the
  first plug (`wsum_split`) and rotates a cyclic word's last plug to the front (`sum_cyc`).
- `BMLProb/ThinExact.lean`: the instance for BML columns. Plugs are full north columns, and a
  gap is good when its walled gap jams (B10.8). `prob_plug_and_jam` gives `P(plug ∧ jam)` as the
  renewal sum of `plug_jam_counts` in `bml/thin_exact.py`, with `J_g = gapJamProb g` and the
  sequence `thinC`. `thin_exact_sandwich` bounds `q` between the plug part and the plug part
  plus `P(no plug ∧ #E ≥ w)`.
- `BMLProb/GapRenewal.lean`: `GapCondition` gap by gap (`gapCondition_iff_gaps`), its weight as the
  renewal sum `Γ_W` of `gap_event` in `bml/thin.py` (`prob_gapCondition`), and Theorem A's upper
  bound in the closed form of `upper` (`jamProb_le_upper`). This is B10.5.
- `BMLProb/TheoremP.lean`: Theorem P (B10.7). `q_W(p) ≤ (p(2−p))^W + W·z^{−W}` for every `W` with an
  explicit rational `z > 1` (`thin_decay`), and `q_W(p) → 0` for every `p < 1`
  (`thin_jamProb_tendsto_zero`).
- `BMLProb/Transpose.lean`: the W×2 orientation (B10.9). Transposition and, on two rows, the
  north half-step preserve the iid weight. So `q` of width 2 and height `W` equals `q` of 2×W
  (`jamProb_two_transpose`), and Theorem P holds on W×2 (`thin_jamProb_tendsto_zero'`).
- `ProbAudit.lean`: checks that the listed theorems exist and use only `propext`,
  `Quot.sound` and `Classical.choice`.

```sh
cd formal/prob
lake exe cache get      # prebuilt Mathlib
lake build
lake env lean ProbAudit.lean
```

Scope: exact rational weights on a fixed finite torus. There are no limits, no real numbers
and no measure theory. The statements and what they leave open are in the
[swarm-links note](../../docs/research/2026-11-27-swarm-dynamics-links.md#1-a-shared-mathlib-pin-and-the-first-iid-bounds-in-lean)
and blueprint B10.5–B10.8. The gap jam weights `J_g` themselves are computed by
`bml/native/gap_jam.c`, not in Lean.
