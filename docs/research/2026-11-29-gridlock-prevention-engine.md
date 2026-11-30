# Gridlock Prevention Engine: R1H advisory pilot

Builds on merged PR #58 (76d5f1450392750818cbee3425a7a3fe3f913fa0).
This is an offline advisory prototype, not an installed traffic controller.

## Admission invariant

For each supplied candidate cycle C, independently establish a geometric lower
length L, ordinary headway upper cap S>0, and total extra upper allowance A.
If a cycle exists under R1H premises, L <= n*S+A. Let U be a conservative upper
bound on the number of potential member vehicles throughout the proposed
control interval. If U*S+A < L, that particular R1H cycle is excluded.
Proof: n<=U implies L<=n*S+A<=U*S+A, contradiction. Equality is not excluded.
The existing Traffic.R1H.count_sound theorem gives the equivalent necessary
count k=max(0,ceil((L-A)/S)). The integer margin k-U is diagnostic, not a
probability or a promise of safety. The guard does not prove the premises.

Use disjoint lane IDs covering all possible member vehicles of C. Sum lane
occupancy upper bounds and ALL upper-bounded additions over the interval;
do not credit predicted departures. Evaluate simultaneous admissions together
and check every supplied cycle, including overlapping cycles. Refuse missing
bounds and duplicate identities; distinguish failed exclusion from actual
gridlock. Never infer global exclusion from a partial inventory. This only
addresses R1H leader cycles, not junction-foe, structural traps or other
deadlocks. No signal command or routing change is issued.

Example (synthetic only): L=300m, S=10.5m, A=54m with an independently justified
maximum of two extra stop-line allowances of 27m. Necessary count is 24.
With U=20, a proposed batch of three is conditionally excluded; four loses
the guarantee. The class bound is a premise, not inferred from junction count.

Run: python sumo/r1h_admission.py -v
Four local Python tests passed, including 5,760 exhaustive integer cases,
overlapping cycles, simultaneous additions, equality and malformed inputs.
This is not a Lean/Python correspondence replay or live SUMO result.

## Implementation and acceptance ladder

| Gate | Required evidence |
|---|---|
| P1 admission arithmetic | Exact guard, explicit unknown refusal, batch and overlap controls (prototype in this increment). |
| P2 formal correspondence | Lean contrapositive, occupancy aggregation and transition preservation; cross-language vectors, kernel replay and axiom audit. |
| P3 network inventory | Source-pinned lane graph, complete feasible-cycle coverage or conservative alternative, independently committed L/S/A; include junction-foe and trap model separately. |
| P4 state evidence | Same-snapshot TraCI observations, freshness, bounded measurement error, vehicle classes, route/move upper bounds and complete simultaneous action accounting; refuse unsupported data. |
| P5 advisory controller | Shadow-mode candidate phase and routing proposals, atomic interval accounting, independent statutory signal clearance checks; baseline fallback is separately validated. No physical actuation. |
| P6 comparative simulation | Matched seeds and demand, fixed-time/adaptive/stochastic routing baselines; compare throughput, total travel time, waiting tails, gridlock frequency/duration, and intervention cost. Pre-register policy, test controls and holdout scenarios. |
| P7 field replay | Independent geometry and clocks (including Lankershim work), sensor error and observed vs counterfactual distinction; no field benefit claims from simulation alone. |
| P8 deployment | Human/operator authority, traffic engineering review, independent safety certification, rollback and live monitoring before any actuation. |

R2 trap detection, waiting-time/service and recovery obligations remain distinct.
R3 may consume a count bound only when its own premises hold. A stochastic
route proposal is admissible only when its conservative batch effect meets
the guard; randomization itself proves no safety. Overly conservative refusal
can cause queues or starvation: prevention, throughput and fairness need
separate checks. Never use this prototype to operate a physical intersection.
The original SUMO scenarios require recovery of archived inputs; new inputs
must be labelled new experiments. No retrospective fitting to the four failures.
