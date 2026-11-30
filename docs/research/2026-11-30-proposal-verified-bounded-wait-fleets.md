# Proposal: verified bounded waiting for grid robot fleets

**Research proposal, 30 November 2026. No result is claimed here.** This note scopes a
direction that the [novelty audit](2026-11-29-novelty-audit-and-literature-review.md)
identifies as novel and of practical use. It states one target theorem, positions it in the
literature, and lists milestones with acceptance criteria.

**Status update (same day).** The open step (§5, item 2) is closed for robots that hop only
along descending moves. See the [Theorem W note](2026-11-30-fleet-wait-theorem.md). Lean proves
the cycle-safe work law, the stall lemma, derived `BlockProgress`, the focal deadline, and the
admission-gated form. M1 and M2 are partly met by `bml/fleet.py` and `tests/test_fleet.py`.
M4 is met for the abstract kernel. The refinement of the cap per component in §7 is now
formalized for arbitrary layouts (`BML/FleetZones.lean`). M5 and M6 remain open.

## 1. Why robot fleets

The lane-graph extension (L1) assumes single-occupancy cells, discrete committed moves,
synchronous phases and known option menus. Human traffic satisfies these only approximately,
which is why the L1→L2 bridge stays uncalibrated. Robots on a warehouse grid or an AGV
guidepath satisfy them **by construction**. For these fleets, theorems about L1 are theorems
about the deployed system, up to correct implementation of the controller.

## 2. Gap in the literature

| line of work | guarantee | missing |
|---|---|---|
| Lifelong multi-agent path finding, e.g. RHCR [LTKK21] | throughput, empirically | the authors state that windowed approaches can deadlock or livelock; their fix is incomplete and can starve an agent |
| Deadlock avoidance in zone-controlled guidepath systems [RR11, RM] | deadlock-freedom; maximally permissive avoidance is NP-hard for static routing, efficient liveness tests with dynamic routing | a bound on **waiting time**; starvation is outside the model |
| Multi-robot deadlock resolution, e.g. [GLS23] | no stable deadlock, by hand proof | machine-checked proofs; per-run certificates |
| Closed blocking networks [KA89] | deadlock-free ⇔ population < capacity of every cycle | waiting bounds under service rules |

I found no work that combines (i) a bound on each vehicle's wait, (ii) re-routing and
arrivals, and (iii) a machine-checked proof against the executed transition kernel, together
with a certificate checker for logs. The search is dated 2026-11-30, and *not found* is not
proof of absence.

## 3. What the repository already supplies

| asset | location | role here |
|---|---|---|
| Trap soundness and greatest trap under re-routing | R2, `BML/RouteTrap.lean` | polynomial certificate that no structural deadlock exists |
| Protected oldest-first service; signal-gap bound `Q = L + P` | [R2 service notes](2026-11-27-r2-signal-merge-service.md) | the scheduling rule |
| Shared-work potential `Φ(t) + M(t) ≤ Φ(0) + D·A(t)` | [R2 shared work](2026-11-27-r2-amortized-work.md), `BML/TrafficWork.lean` | bounded wait on **acyclic** regions |
| Cycle-capacity counting (G1, Thm 3, R1/R1H) | `theorems.md` §2, [R1H](2026-11-29-r1h.md) | admission budgets on cyclic regions |
| Event kernel tied to recorded trajectories | [R2 events](2026-11-28-r2-events-observations-and-work.md) | log certification |

The shared-work note says the argument "does not extend to cycles simply by choosing a rank
witness". Warehouse grids are made of cycles. **Closing that gap is the research content of
this proposal.**

## 4. Model

- A finite directed graph `G = (V, E)` of cells, with capacity one per cell.
- Robots `r` carry a task, which is a sequence of goal cells, and a finite option menu
  `O_r(t) ⊆ out(pos_r)` of next cells. Each menu contains a step that does not increase a
  fixed goal distance.
- Moves follow CLASSIC two-phase exclusion: target vacancy is read at the start of the
  half-step, as in the existing kernel.
- An **admission controller** decides when new robots and new tasks enter a region
  `R ⊆ V`.
- **Protected oldest-first service** (§3): after waiting `L` half-steps a robot is
  protected, and every vacant cell goes to its oldest protected legal claimant.

## 5. Target theorem

Let `𝒞` be the strongly connected components of `G` restricted to the legal moves, and let
`girth(C)` be the shortest directed cycle in `C`.

> **Theorem W (target).** Suppose the admission controller keeps, at every time,
> `|robots in C| ≤ girth(C) − 1` for every `C ∈ 𝒞` (cycle-capacity admission), and
> admits at most `A` robots into `R` during the horizon. Suppose every option menu
> contains a move that decreases the robot's goal distance whenever its current goal is
> not reached. Then under protected oldest-first service, every robot that has not
> reached its goal makes a move within
> `W* = Q · (Φ₀ + (D+1)·A + c(𝒞))` half-steps, where `D` is the region's diameter,
> `Φ₀` its initial potential, and `c(𝒞)` an explicit term for cycle traversals, to be
> determined.

Proof components and status:

1. **No trap.** Cycle-capacity admission rules out a fully occupied cycle. By Thm 2 and
   R2(a) every trap needs one, so the greatest trap is empty at all times. *(Composition
   of existing results; needs a Lean statement for general `G`.)*
2. **Progress on cycles.** This is the open step. The height potential must be replaced by
   one that still decreases when a robot moves along a cycle. Candidates:
   - lexicographic (goal distance, age) potentials;
   - a vacancy-circulation argument: under the strict cap, every cycle has a hole, and
     protected service makes the hole advance against the cycle direction within `Q`
     steps.
3. **Starvation-freedom.** Protected oldest-first service orders the protected claimants,
   so a protected robot is overtaken at most a bounded number of times, as in R2.

**Falsification first.** Before any proof, search exhaustively on small grids (3×3 to 5×5
with arrivals) for runs that satisfy the hypotheses and violate any linear-in-`N` bound. The
R2 notes already show such instances when service is absent.

## 6. Milestones and acceptance criteria

| # | deliverable | accepted when |
|---|---|---|
| M1 | Executable grid-fleet kernel reusing `previewMoves`/`halfStep` semantics | replays the existing R2 traces bit-for-bit; property tests for exclusion and conservation |
| M2 | Exhaustive counterexample search for Theorem W's hypotheses | a report of the worst observed wait against `N, D, A` on every grid up to 25 cells; any violating trace is kept as a regression test |
| M3 | Prose proof of Theorem W, or a corrected statement | reviewed against M2's data; `c(𝒞)` explicit |
| M4 | Lean proof on the actual kernel | `#print axioms` clean; added to the coverage register |
| M5 | Log certifier: trap-freedom and wait bounds checked on recorded fleet logs | positive and mutation-rejection controls, as in the R2 data layer |
| M6 | Benchmark against RHCR on standard warehouse maps | throughput, 99th-percentile and maximum wait, and admission-cap utilization; the price of the guarantee stated as throughput lost per unit of worst-case wait removed |

M1–M2 are cheap and decide whether M3 is worth attempting.

## 7. Risks and non-goals

- **The cap may be too conservative.** `girth(C) − 1` per component can be far below the
  density at which practical warehouses run. The mitigation is to refine the cap per cycle
  rather than per component, as Kundu–Akyildiz do, and to measure the cost in M6.
- **The bound may be loose.** A linear worst-case bound can be correct and still useless in
  practice. M6 reports observed against certified waits.
- **Non-goals:** continuous kinematics, communication delays, and optimal throughput.
  Planning stays with existing planners; this layer only guarantees execution.

## References

- [GLS23] J. Grover, C. Liu, K. Sycara, *The before, during, and after of multi-robot deadlock*, IJRR (2023). https://journals.sagepub.com/doi/10.1177/02783649221074718
- [KA89] S. Kundu, I. F. Akyildiz, *Deadlock free buffer allocation in closed queueing networks*, Queueing Systems 4 (1989). https://doi.org/10.1007/BF01150855
- [LTKK21] J. Li, A. Tinka, S. Kiesel, J. W. Durham, T. K. S. Kumar, S. Koenig, *Lifelong multi-agent path finding in large-scale warehouses*, AAAI 2021. https://arxiv.org/abs/2005.07371
- [RM] S. Reveliotis, T. Masopust, efficient liveness assessment for dynamically routed zone-controlled guidepath systems. https://www2.isye.gatech.edu/~spyros/publications/Med-19.pdf
- [RR11] S. Reveliotis, E. Roszkowska, NP-hardness of maximally permissive deadlock avoidance for statically routed guidepath traffic (as cited in [RM] and https://www2.isye.gatech.edu/~spyros/publications/Nazeem-Rev-TASE.pdf).
