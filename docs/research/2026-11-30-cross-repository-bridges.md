# Cross-repository bridges: arborescent tangles, isnad graph, BML

**Research note — 30 November 2026.** This note records where results, methods and
infrastructure in `larsbx/arborescent-tangle-research` (ART) and `larsbx/isnad-graph-lab` (IGL)
touch this repository. Each item is graded:

- **established**: proved or checked in the other repository;
- **candidate**: the mathematics lines up, but no statement here is proved;
- **proposal**: tooling only.

Nothing in this note is a new BML theorem.

## 1. Rule 184 is the parallel ring slide (established there; transfer open)

ART's A4.10 formal ring-slide calculus at one base allows only the adjacent swaps `RO ↔ OR`.
Read R as a car and O as an empty cell. One base is then a single lane of exclusion with
**closed ends**, and the sorting distance is the inversion count `I(w)`.

ART A4.10.4 proves in Lean (`Arborescent.inv_slide`, `Arborescent.countP_words_inv`) that each
slide lowers `I` by exactly one. The Gaussian binomial `[o+r choose r]_q` therefore normalizes
the reversible ASEP blocking measure `q^I`. That identity is classical prior art (Liggett 1976;
Sandow–Schütz 1994), and should be cited if this repository ever uses the q-weighted lane law.

Firing every RO pair at once is well defined, because two such pairs never overlap. That
parallel update is elementary CA rule 184, i.e. one CLASSIC lane.

**Update (A4.10.5).** The closed-ends sorting time is now proved in ART: `T(w) = max_{d_k>0}(d_k + r − k)`.

**Candidate transfer.** The protected-queue release time ([note](2026-11-18-protected-queue-gridlock-delay.md),
`Delay.lean`) bounds when a guarded rear car first moves. A closed-ends version would bound the
**parallel** sorting time of ART's slide words, which ART does not have; it has only the
sequential distance `I(w)`. The lanes here are cycles, so the boundary condition differs, and
no statement is claimed.

## 2. Counting modulo torus symmetry (candidate; finite counts done)

Done for W·H ≤ 12: [translation orbit counts](2026-11-30-translation-orbit-counts.md).

This repository counts configurations without quotienting by symmetry. There is no Burnside,
necklace or Pólya computation under `bml/`, `formal/` or `docs/`.

ART counts presentations modulo a finite group by Burnside, with exact fixed-point series
(`flips.burnside_flip_counts`, kernel-checked values in `formal/lean/Arborescent/Syntax.lean`).

Natural targets here are the numbers of the following, modulo the translation group ℤ_W × ℤ_H
of `TorusTranslation.lean`:

- the extremal free-flow sets of Theorem F;
- the frozen configurations encoded by the 21 Wang tiles;
- the W+H … WH TRAIN jam populations.

Burnside's lemma reduces each count to configurations fixed by a translation. Those are periodic
with period dividing gcd-type quantities, which `Cosets.lean` already controls.

## 3. Generating functions for thin tori (candidate)

B10 (the 2×W and W×2 tori, and the bounds `L_W ≤ q_W ≤ U_W` behind Theorem M) is
transfer-matrix shaped. ART's A3.3 (`guarded_asymptotics.py`) shows the method: an exact
algebraic generating function, plus a dominant-singularity bracket certified in exact
rationals. The same method applied here could replace per-W certificates with an exact
asymptotic in W. This needs the B10 weight to be written as a finite automaton; that has not
been checked.

## 4. One certificate kernel for three repositories (proposal)

`BML/Absorption.lean` classifies each trajectory as hit, safe or unresolved. It is one instance
of a pattern that recurs in all three repositories:

| repository | positive | negative | otherwise |
|---|---|---|---|
| here, `Absorption.lean` | target hit | non-target state repeats | unresolved |
| ART, `Arborescent/Certificate.lean` | replayed trace | preserved invariant differs; closed exploration without target | unresolved |
| IGL, `Chronology.lean` | `unrefuted_complete` | `refuted_sound` | unknown |

ART's `Certificate.lean` is generic in the state type and step relation, and core-only like
`BML`. The plan is to move it to `larsbx/finite-math-kernels` and vendor it into each
repository, as IGL already vendors that repository by pinned hash. This is blocked only on
repository access from the authoring session.

## 5. Weakest-link status over the blueprint (proposal)

IGL grades an isnad by its weakest link and proves that appending never improves the grade
(`append_no_better`). The same algebra applies to [`blueprint.md`](../../formal/blueprint.md):

- its "Depends on" column is a dependency DAG;
- the [novelty audit](2026-11-29-novelty-audit-and-literature-review.md) gives each result a
  status.

The status a result can claim is the worst status of anything it depends on. A CI check of
`coverage.json` against that rule would flag a kernel-checked result whose dependency is still
a prose proof.

## 6. Toolchain alignment (proposal)

All three repositories pin Lean 4.34.1. Quint differs: 0.33.1 here (`formal/quint/package.json`)
and 0.33.0 in IGL (`formal/toolchain.toml`). IGL pins Lean and Apalache by sha256 in one TOML
file, and ART now copies that layout. Adopting it here would make the three installs identical.

## Status and open items (updated 30 November 2026)

| # | item | status | next step / completion criterion |
|---|---|---|---|
| 1 | Rule 184 = parallel ring slides | **done** for the closed segment (ART A4.10.5): the sorting time is `T(w) = max_{d_k>0}(d_k + r − k)`, i.e. each car leaves one round after the car in front. Proved in prose, checked on all words with n ≤ 16, Lean-checked for n ≤ 8 | Open in this repository: compare with the protected-queue release time on cycles, where the lane has no wall |
| 2 | Counting modulo ℤ_W × ℤ_H | finite counts **done** for W·H ≤ 12 ([note](2026-11-30-translation-orbit-counts.md), PR #61) | Prove observation 1 there: every jam with min(W, H) cars is a single full lane. This sharpens G1 at its lower boundary. **Done when** proved in prose and checked in Lean against `Gridlock.lean` |
| 3 | Thin-torus generating functions | **open** | Write the B10 weight as a finite automaton, then derive the rational generating function and a certified dominant-root bracket in exact rationals (ART A3.3 method). **Done when** the bracket reproduces the per-W B10 certificates |
| 4 | Shared certificate kernel | **blocked**: `larsbx/finite-math-kernels` was not attachable from the authoring session | Move `Arborescent/Certificate.lean` there and vendor it here. **Done when** `Absorption.lean`'s hit/safe soundness is restated as its instance |
| 5 | Weakest-link status over the blueprint | **deferred**: vacuous today, since B0–B9 are kernel-checked and nothing depends on B10 (the only partial row) | Revisit when a partial or prose-only row gains a dependent; then check `blueprint.md`'s "Depends on" column in CI |
| 6 | Toolchain alignment | **done**: Lean 4.34.1 and Quint 0.33.1 in all three repositories (IGL PR #16). Quint 0.33.1's REPL defaults to a downloaded Rust evaluator; this repository already passes `--backend=typescript` everywhere | Keep the pins equal when any repository moves |
