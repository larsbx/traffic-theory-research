# Novelty audit and literature review

**Research note, 29 November 2026.** This note checks the repository's results against the
published literature. Each result gets a verdict on whether it is likely to be new. The
research notes say "no novelty claim" throughout, and that stays the default. The verdicts
below say where a claim would be *defensible* if one were made, and where it would not.

**Method and limits.** I did targeted web and arXiv searches on 2026-11-29, read primary
sources where they were reachable (arXiv HTML for Shi 1995/1999, Austin–Benjamini 2006,
Olmos–Muñoz 2015), and ran checks with the repository's own `bml` package. Entries marked
† are cited from background knowledge and were not re-read for this note. A search can show
only that a statement was **not found**, never that it is new. Every "candidate" verdict
below means *not found in the sources searched*.

## Verdict scale

| code | meaning |
|---|---|
| **P** | Published: the statement, or a strictly stronger one, is in the literature. |
| **P\*** | Published informally: asserted or argued heuristically, or only for squares. The repository supplies the first rigorous, general, or machine-checked proof that I found. |
| **E** | Routine: a standard technique applied to this model, or an elementary consequence. Correct, but not a research contribution by itself. |
| **C** | Candidate: not found in the literature searched. |
| **F** | Formalization novelty: the mathematics is P/P\*/E, but no prior machine-checked version was found. |

---

## 1. Literature map

### 1.1 BML: physics and numerics

- **Biham–Middleton–Levine 1992** [BML]: the model, a numerical jam transition, and
  footnote 7 giving 2/3 as the densest free flow on squares.
- **Nagatani 1993†; Cuesta–Martínez–Molera–Sánchez 1993†; Fukui–Ishibashi 1996†:** early
  variants and mean-field treatments. None has rigorous extremal results.
- **Tadaki–Kikuchi 1994** [TK]: two kinds of jam (self-organised at low density, random at
  high density), told apart by diagonal correlations.
- **Shi 1995, 1999** [Shi95, Shi99]: square N×N, the CLASSIC blocking rule. Lemma 1 says
  each anti-diagonal of a moving configuration holds one species. Lemma 2 says a moving
  configuration has an empty anti-diagonal. Lemma 5 says a circular blocking path has length
  N (one species) or 2N (two species). The papers state "upper/lower critical densities" as
  theorems, with sketchy proofs. A heuristic fit gives p_c(N) ≈ 0.76·N^−0.14. **The
  repository does not cite these papers.** See §3.1 for a direct conflict with Theorem F.
- **D'Souza 2005; Linesch–D'Souza 2008** [DS, LD]: intermediate phases, dependence on aspect
  ratio, and periodic intermediate states on Fibonacci rectangles and on squares. Numerical.
- **Olmos–Muñoz 2015** [OM]: anisotropic finite-size scaling, with ρc∥ = 0.521(2),
  ρc⊥ = 0.283(2) and θ = 1.64(3). Numerical and mean-field.
- **Lu 2015** [Lu]: a D-dimensional family of elementary-CA generalisations that includes
  BML. Simulation only.
- **Hertzberg Rabinovich–Biham–Katzav 2026** [HBK]: a structural description of free-flow
  periodic (FFP) states on squares, the asserted L²/3 capacity, and a distance D whose
  invariance at D = 0 is proved. The relaxation results are numerical. **The same group's
  rule-184 first-passage paper** [HBK-1D] (arXiv:2605.19023) is relevant context for the
  repository's first-stop and tagged-wait notes, and is not cited.

### 1.2 BML: rigorous mathematics

- **Angel–Holroyd–Martin 2005** [AHM]: for p near 1, the jammed phase on ℤ² and on growing
  tori of bounded aspect ratio. This is the only rigorous fixed-density theorem.
- **Austin–Benjamini 2006** [AB], under the TRAIN rule on N×N:
  - Proposition 1: speed one when m < N/2.
  - Proposition 6: a stuck configuration exists ⇔ m ≥ 2N.
  - Proposition 8: n log n cars of each colour, placed uniformly at random, never become
    stuck a.a.s. See §3.2.
  - Questions 5, 7 and 9 are open problems.
- **Benjamini–Gurel-Gurevich–Izkovsky 2008** [BGI]: a single-junction BML (one row and one
  column). Speed ≤ min(1, 1/(2p)), with optimal speed reached for every p. **Not cited in
  the repository.** It is the nearest rigorous analogue of the repository's thin-torus and
  merge results.
- **Kozlov–Tatashev–Yashina 2023; Yashina–Tatashev 2023/2024** [KTY, YT, YT24]: the
  Buslaev-net framing. Sufficient condition m ≤ gcd/2 (n-dimensional); necessity of
  gcd ≥ 3 for mixed free flow.

### 1.3 Adjacent theory

| area | key sources | relevance |
|---|---|---|
| 1D traffic CA | rule 184, Nagel–Schreckenberg 1992; Fukś exact rule-184 relaxation†; [HBK-1D] | single-lane kernels; first-passage times |
| Tilings | Wang 1961†, Berger 1966†, Kari/Culik 1996†, Jeandel–Rao 2015†; every nearest-neighbour SFT recodes to Wang tiles (folklore†) | the 21-tile recoding of frozen states |
| Quasicrystals | Baake–Grimm† and the model-set references already cited | Fibonacci staircase and diffraction |
| Deadlock | Coffman–Elphick–Shoshani 1971; Holt 1972 (graph reduction, knots); Knapp 1987† (OR model) | R2 trap and knot criterion |
| Blocking queueing networks | **Kundu–Akyildiz 1989** [KA]: a closed BAS network is deadlock-free ⇔ K < Σ capacity on every cycle; Liebeherr–Akyildiz 1993 [LA] (multiple chains) | **the direct analogue of G1, girth (Thm 3) and R1. Not cited.** |
| Urban gridlock / MFD | Daganzo 2007 (gridlock, network exit function); Geroliminis–Daganzo 2008; Daganzo–Geroliminis 2008 (cut-based variational MFD bounds) | R3–R5 |
| Throughput / queues | Ford–Fulkerson max-flow min-cut†; Little/Stidham sample-path law; network calculus (Cruz, Le Boudec–Thiran)†; max-pressure (Varaiya 2013†, Tassiulas–Ephremides 1992†) | R4, R5, R2 service bounds |
| Digital lines | Freeman 1970†, Bruckstein 1991†, Lothaire (Sturmian words)† | P4 Sturmian free speed |
| Formalization | Šilvási–Tomášek, a Lean CA library on bounded grids [ST]; Game-of-Life demos in Lean† | the only CA formalizations found. **No machine-checked traffic CA was found.** |

---

## 2. Novelty register

Results are grouped by area. "Nearest prior art" names the closest source found.

### 2.1 Deterministic extremal results (CLASSIC)

| result | nearest prior art | verdict |
|---|---|---|
| G0: gridlock = fixed point | folklore; [AB] | **E** (F in Lean) |
| G1: a jam with n cars exists ⇔ min(W,H) ≤ n ≤ WH | [Shi95] Lemma 5 (square, minimal circular path N); [AB] Prop 6 (TRAIN, 2N); [KA] (same cycle-capacity principle in queueing networks) | **P\*** for squares; the rectangle, every exact count, and the winding proof are **C** but routine-adjacent |
| G2: gridlock never forced below full density | none found | **C** (elementary) |
| Lemma R: free-flow characterization (cosets mod gcd) and lcm return | [Shi95] Lemmas 1–2 (square, partial); [HBK] (square, asserted); [YT] (gcd ≥ 3 necessity) | **P\*** on squares; **C** for the rectangular coset form; **F** |
| Theorem F: capacity (WH/g)·⌊2g/3⌋ for g ≥ 2, max(H⌊W/2⌋, W⌊H/2⌋) for g = 1, every smaller count | [BML] fn 7 and [HBK] (2/3 on squares); [Shi95/99] **contradicts** it (§3.1) | **C**: the strongest deterministic candidate |
| B7/B7.6: speed one when 2m ≤ gcd, with deadline lcm(W,H)·m(g−2) | [KTY] Thm 1 (threshold, finite expected time); [AB] Prop 1 (square) | threshold **P**; explicit blockage count and deadline **C** (quantitative); **F** |
| Non-monotonicity witnesses (4×2, 3×4) | none found; HBK and D'Souza discuss non-monotone *phase* behaviour in density, not per configuration | **C** |
| Theorem U: genuine un-jamming ⇔ min ≥ 2 ∧ max ≥ 4 | none found | **C** |
| Exhaustive tables up to 25 cells | none found at this scale | **C** (computational) |
| Eventual periodicity and the 3^{WH} decision horizon | pigeonhole | **E** (F) |

### 2.2 TRAIN rule

| result | nearest prior art | verdict |
|---|---|---|
| T: least stuck count W+H on rectangles; none for singleton dimensions | [AB] Prop 6 (N×N, 2N) | **E/C** (rectangular extension); **F** |
| Square speed one when 2·pop ≤ N, equality case included | [AB] Prop 1 (strict) | **P**; equality case **C** (minor); **F** |
| Thin-torus rigidity B10.1–B10.4 | none found | **C** |

### 2.3 Probability at finite size (CLASSIC, iid μ_p)

| result | nearest prior art | verdict |
|---|---|---|
| S = J ∪ R (tagged fixation identity) and Palm comparison \|f_L − q_L\| ≤ … | [AHM] (fixation on ℤ², different object) | **C** |
| M = J ∖ R up to an exponentially rare event | none found | **C** |
| Shrinking no-gridlock window p_L·L ≤ 2 log log L − … | [AB] Prop 8 (TRAIN, about log L scale, but see §3.2) | **C**, and possibly the first *complete* proof of any sub-critical vanishing window |
| Lane-profile obstruction: profile-only certificates have acceptance → 0 | none found | **C** (a meta-theorem) |
| Disjoint-strip capacity bound | none found | **C** (extends the strip argument) |
| Guarded-queue logarithmic delay; diagonal cuts (√log L); guarded barriers (log L, uniform log L / log log L); late tagged waits | none found; [HBK] measures τ⊥ ∝ L numerically | **C**: rigorous, but they control finite horizons only |
| Certified hit/safe/unresolved bounds, Lean soundness | none found for BML | **C** (method) and **F** |
| Maximal-core and path-mass reductions; stopped-core counts | none found | **C** (reductions) |
| Finite monotonicity of q_L for WH ≤ 22, 24-cell shapes, 5×5; fixed-count failures | none found | **C** (computational) |
| Theorem M (q not monotone on 2×W, W ≥ 24); Theorem P (q_W(p) → 0 for every p < 1) | [AHM] excludes thin tori; [BGI] (single junction, related) | **C**: notable |
| Relaxation obstructions (HBK defect descent fails, vacancy cuts) | [HBK] (the defects themselves) | **C** (negative results about HBK's quantities) |
| Binomial law of the east count; Theorem A upper bound in event form | elementary | **E** (F in Mathlib) |

### 2.4 Tilings and spectra

| result | nearest prior art | verdict |
|---|---|---|
| Two forbidden pairs ⇔ frozen | direct | **E** |
| 21-Wang-tile recoding of frozen states | folklore SFT→Wang recoding† | **E**: explicit tile count new as far as found |
| Fibonacci staircase, its projection, winding constraint | [DS], [LD] (Fibonacci rectangles, numerical); Sturmian theory | **E** |

### 2.5 Lane graphs and real traffic

| result | nearest prior art | verdict |
|---|---|---|
| Prop 1 (reduction to BML), Thm 2 (β-cycle certificate) | Holt 1972 (single-request wait-for cycle) | **E** |
| Thm 3 / R1: a gridlocked loop holds ≥ girth, or ≥ k_jam·L(C) | **[KA] cycle-capacity criterion**; Daganzo 2007 (congestion loops) | **P\*** in principle; the continuous headway form and R1′ box correction are **E** |
| Thm 8 / R2: trap soundness, greatest trap by deletion | Holt reduction; OR-model knot (Knapp†) — the repo cites [19] | **P** as deadlock theory; applying it to re-routing traffic is **E/C** |
| R2 service bounds (signal gaps, protected oldest-first service, shared-work potential Φ + M ≤ Φ₀ + D·A, merge obstruction) | aging/starvation-freedom; network calculus†; max-pressure† | **C** in this model; the techniques are standard |
| R3: loop-closure time t\* | elementary fluid bound | **E** (useful) |
| R4 / Thm 5: throughput ≤ min cut of λ_e·s_e | max-flow min-cut; Daganzo–Geroliminis 2008 cut bounds | **P/E** |
| R5: Little-law MFD envelope Φ ≤ min(N̄·v_f/ℓ̄, F\*) | Little/Stidham; Daganzo 2007 (exit function); Daganzo–Geroliminis 2008 (triangular/variational envelope) | **E**: the envelope is close to the published variational bounds |
| P4 / Thm 6: Sturmian free speed | digital straight lines† | **P** (application **E**) |
| Data correspondence and Lean event kernel (R2 observations) | none found | **F** / method |

### 2.6 Formalization as a whole

No prior Lean, Coq or Isabelle formalization of BML, TRAIN or any traffic cellular
automaton was found. The nearest is [ST], a general bounded-grid CA library with no traffic
dynamics. The kernel-checked G1/G2/R/F/B7/T/U/S results, the Mathlib probability layer, and
Quint replay are therefore **F** as a body of work. On present evidence this is the
repository's clearest claim to priority.

---

## 3. Findings that need action

### 3.1 Shi's upper bound conflicts with Theorem F

[Shi95] Theorem 1 bounds the density of a moving configuration on N×N by about 1/2
(1/2 + (N−4)/2N² for even N, 1/2 − 1/N² for odd N). It states that BML's 2/3 "is false".
[Shi99] Theorem 3 gives 1/2 or 1/2 − 1/2N instead, so the two versions do not agree.

The repository's executable maximizer settles the question for the CLASSIC rule as Shi
describes it (blocked if the target is occupied at the start of the half-step):

```
$ python3 -c "from bml.extremal import max_free_config; ..."
L=3: 6 cars, density 2/3, every car moves every step: True   (also L=6, 9, 12)
[[2 1 0]
 [1 0 2]
 [0 2 1]]
```

This agrees with [BML] fn 7, [HBK] and the Lean proof of Theorem F. Either Shi's "moving
configuration" means something stronger, or the bound is wrong. The HTML rendering was
LaTeXML, so a garbled equation cannot be ruled out. **Recommendation:** cite
[Shi95, Shi99] in `theorems.md` §5 and add one sentence recording the conflict. Shi's
square-lattice Lemmas 1–2 and 5 also belong in the prior-art lines for Lemma R and G1.

### 3.2 Austin–Benjamini Proposition 8 has a gap at later times

[AB] Prop 8 places n log n cars of each colour uniformly at random. Its one-sentence proof
uses this necessary condition for a stuck state: *some horizontal mover in every column and
some vertical mover in every row*. A random placement a.a.s. violates the condition. **But
the condition is checked only at time 0, and neither count is conserved.** Horizontal
movers change column and vertical movers change row. The conserved quantities are the
transposes (horizontal movers per row, vertical movers per column). This is exactly the
"initial-loop bound does not control eventual jamming" issue that `theorems.md` §8 warns
about. A direct check finds 8×8 configurations, under both rules, that violate the
condition at t = 0 and are stuck by t = 300:

```
classic: violates AB condition at t=0 yet eventually stuck: True
train:   violates AB condition at t=0 yet eventually stuck: True
```

These are moderate-density instances, not counterexamples to Prop 8's asymptotic claim.
They show only that the written argument controls time 0 and nothing later.

Consequences:

- The repository's CLASSIC window p_L·L ≤ 2 log log L − 4 log log log L − 2 rests on
  conserved strips (`BML/Lanes.lean`). Its window is narrower than Prop 8's nominal one,
  but **its proof is complete**. A careful note should say so explicitly. It should not
  call the window weaker than a known result.
- An analogue of Prop 8 at the log L scale, under either rule, is a natural open target.
  It would be a genuine improvement.
- `theorems.md` lists Prop 8 in the [AB] row but never discusses it. The probability note
  should cite it.

### 3.3 Uncited prior art

| add | where | why |
|---|---|---|
| Kundu–Akyildiz 1989; Liebeherr–Akyildiz 1993 | paper §§3, 7; R1; G1 remark | the cycle-capacity deadlock criterion in closed blocking networks is the abstract form of G1, Thm 3 and R1 |
| Shi 1995, 1999 | `theorems.md` §§2, 5 | partial square-lattice R, G1 heuristics, and the conflict in §3.1 |
| Benjamini–Gurel-Gurevich–Izkovsky 2008 | thin-torus note; R2 merge notes | nearest rigorous analogue (single junction) |
| Tadaki–Kikuchi 1994; Olmos–Muñoz 2015 | `theorems.md` §7 | the numerical context for p_c and the two kinds of jam |
| HBK rule-184 first-passage (arXiv:2605.19023) | protected-queue and tagged-wait notes | exact first-stop distributions in 1D |
| Daganzo 2007; Daganzo–Geroliminis 2008 (variational bounds) | R3–R5 | R5's envelope is close to the published cut-based MFD bounds |

---

## 4. Actions taken

| §3 item | change |
|---|---|
| 3.1 Shi conflict | `theorems.md` §5 records Shi's bounds, the conflict, and the square-lattice parts of Lemma R. §2 adds the G1 prior-art paragraph. `tests/test_literature_checks.py::test_free_flow_reaches_density_two_thirds` checks density 2/3 for L = 3, 6, 9, 12. |
| 3.2 AB Prop 8 | The [AB] row in `theorems.md` §0 now describes Prop 8 and the gap. The probability note has a comparison after Theorem 6a, and AB is in its reference list. The tests check deterministic 3×3 witnesses, one per rule, that violate the time-0 condition and are stuck within two rounds. They also check that the conserved profiles are the transposes. |
| 3.3 citations | Kundu–Akyildiz: `theorems.md` §2, the paper (after Thm 3 and Thm 7, ref [24]), and the R1 prior-art paragraph. Daganzo 2007 and Daganzo–Geroliminis 2008: paper (Thm 11 remark, ref [25]) and R5. BGI: thin-torus §5. HBK-1D: the protected-queue §5 and late-tagged-waits notes. Tadaki–Kikuchi, Olmos–Muñoz and Shi's p_c fit: `theorems.md` §7. The paper PDF is rebuilt. |

Not done: no novelty claim was added anywhere, consistent with the repository's convention.
The verdicts in §2 stay advisory.

## 5. Summary

The strongest candidates, if the repository ever asserts novelty, in order:

1. **The body of machine-checked BML/TRAIN theory** (F). No prior formalization found.
2. **Theorem F**, the rectangular capacity formula with the g = 1 branch (C). Only the
   square value is in print, and one published paper contradicts it.
3. **The thin-torus Theorems M and P**: non-monotone q and no jammed phase on 2×W (C).
4. **Theorem U** and the non-monotonicity witnesses (C).
5. **S = J ∪ R**, the lane-profile obstruction, and the complete proof of a CLASSIC
   vanishing window. The last matters given the gap in §3.2 (C).
6. **The explicit B7 deadline** lcm(W,H)·m(g−2) (quantitative C over the [KTY] threshold).

Results that should not be presented as new: G0; 2/3 on squares; gcd ≥ 3; the 2m ≤ gcd
threshold; AB Props 1 and 6 on squares; R4; the Sturmian free speed; the deadlock-theory
core of Thm 2/Thm 8/R2; and the cycle-capacity principle behind R1. Theorem 3 and G1
restate that principle for this model.

The central open problem is a positive p_c for CLASSIC BML on growing tori, with jam
probability tending to 0 below it. It remains open in the literature (AHM; AB Questions 7
and 9; HBK). I found no claimed resolution.

## References

- [AB] T. Austin, I. Benjamini, arXiv:math/0607759v3 (2006). https://arxiv.org/abs/math/0607759
- [AHM] O. Angel, A. E. Holroyd, J. B. Martin, Electron. Commun. Probab. 10 (2005) 167–178. https://arxiv.org/abs/math/0504001
- [BGI] I. Benjamini, O. Gurel-Gurevich, R. Izkovsky, *The Biham–Middleton–Levine traffic model for a single junction*, Progress in Probability 60 (2008) 97–116. https://arxiv.org/abs/math/0703201
- [BML] O. Biham, A. A. Middleton, D. Levine, Phys. Rev. A 46 (1992) R6124. https://arxiv.org/abs/cond-mat/9206001
- [DS] R. M. D'Souza, Phys. Rev. E 71 (2005) 066112. https://arxiv.org/abs/cond-mat/0402351
- [HBK] G. Hertzberg Rabinovich, O. Biham, E. Katzav, arXiv:2601.01180 (2026). https://arxiv.org/abs/2601.01180
- [HBK-1D] Same group, *First-passage processes in a deterministic one-dimensional cellular automaton model of traffic flow*, arXiv:2605.19023 (2026). https://arxiv.org/abs/2605.19023
- [KA] S. Kundu, I. F. Akyildiz, *Deadlock free buffer allocation in closed queueing networks*, Queueing Systems 4 (1989). https://doi.org/10.1007/BF01150855
- [KTY] V. V. Kozlov, A. G. Tatashev, M. V. Yashina, arXiv:2310.02291 (2023). https://arxiv.org/abs/2310.02291
- [LA] J. Liebeherr, I. F. Akyildiz, *Deadlock properties of queueing networks with finite capacities and multiple routing chains* (1993). https://libraopen.library.virginia.edu/handle/item/6765
- [LD] N. J. Linesch, R. M. D'Souza, Physica A 387 (2008) 6170. https://arxiv.org/abs/0709.3604
- [Lu] D. L. Lu, arXiv:1501.00733 (2015). https://arxiv.org/abs/1501.00733
- [OM] L. E. Olmos, J. D. Muñoz, arXiv:1502.04587 (2015). https://arxiv.org/abs/1502.04587
- [Shi95] Y. Shi, *Self-organization, ergodicity breaking, phase transition and synchronization in two-dimensional traffic-flow model*, arXiv:adap-org/9509003. https://arxiv.org/abs/adap-org/9509003
- [Shi99] Y. Shi, *Self-organization in BML traffic flow model: analytical approaches*, Commun. Theor. Phys. 31 (1999) 85–90. https://arxiv.org/abs/cond-mat/9912386
- [ST] F. Šilvási, M. Tomášek, Lean formalization of bounded grids and computable cellular automata (Acta Electrotechnica et Informatica, 2020). https://aei.fei.tuke.sk/papers/2020/1/5_Silvasi.pdf
- [TK] S. Tadaki, M. Kikuchi, Phys. Rev. E 50 (1994) 4564. https://arxiv.org/abs/patt-sol/9409004
- [YT] M. V. Yashina, A. G. Tatashev, arXiv:2311.17120 (2023). https://arxiv.org/abs/2311.17120
- [YT24] M. V. Yashina, A. G. Tatashev, Math. Methods Appl. Sci. 47 (2024) 14341–14352. https://doi.org/10.1002/mma.10276
- Daganzo, C. F., *Urban gridlock: macroscopic modeling and mitigation approaches*, Transp. Res. B 41 (2007) 49–62. https://doi.org/10.1016/j.trb.2006.03.001
