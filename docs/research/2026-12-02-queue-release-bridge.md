# Cross-repository queue release (2 December 2026)

Source anchors: [ART #81](https://github.com/larsbx/arborescent-tangle-research/pull/81), merge 6c47e8b9603f3a1cc123deeabdfa2b6f2581c441; [traffic #64](https://github.com/larsbx/traffic-theory-research/pull/64), merge e0e845c718ad9f2db7c2649b02f6a5967b35ec46. Both use snapshot exclusion; neither provides an intersection service guarantee by itself.

## Closed segment
Index front first. Residual d_k is the number of holes to the right of the ring. The adjacent gap equals D_k-D_(k-1); the virtual front residual is zero. The parallel tick subtracts one iff D_k>D_(k-1). Order is invariant for nondecreasing d. The deadline is zero if d_k=0, otherwise max(d_k,tau_(k-1)+1), with virtual deadline zero. Induct on time: at a tight positive envelope D_k=tau_k-t, the predecessor has residual at most tau_k-t-1, so the ring moves. If the envelope is not tight the ring can stay. The lower bound follows by unit speed and the fact that a completed displaced follower's predecessor was already done one snapshot earlier. Hence D_k(t)=0 iff tau_k<=t. Unroll to obtain A4.10.5. This is a closed-segment result, not a cyclic sorting theorem. The indexed and one-step word refinement Lean modules are candidates; the general list/index, position/count, iterate, max-fold and sorted/fuel correspondence remains open.

## Pure cyclic lane
Let W>r>0, with r cars and initial clockwise gaps g_i summing to W-r. Let C_i(j) be the completion time of move j, with C_i(j)=0 for j<=0. Under unconditional synchronous service and no overtaking,

    C_i(j)=1+max(C_i(j-1), C_leader(i)(j-g_i)).

At the first snapshot after both dependencies, the next cell is vacant and the car moves. The dependencies are well-founded: self edges reduce j, and a complete circuit of leader edges reduces j by the positive total gap. Full occupancy has no seed; no finite first-movement time exists. The cyclic theorem is proved in prose, not Lean.

## CLASSIC protection and intersections
The existing GuardedEastQueue (importing Delay) gives a main run of T+1 cars, a following hole and a lower E guard of length T. A suffix at offset j inherits parameter T-j and the same hole. The original tag therefore first moves at zero-based round T-j (completion T-j+1), including translated wrapping queues. Distinct footprint conditions W>=T+2 and H>=2 suffice. This is a first-event guarantee, not a multi-move or eventual non-gridlock guarantee.

For a fixed ordered cohort with no untracked same-lane blockers, let M=max of the two event dependency times. Require joint vacancy and grant at the actual movement phase within B>=1 rounds after M while the event is pending. Then M+1<=C<=M+B; a DAG induction yields a finite deadline. Separate vacancy and grant recurrence is insufficient. For a contiguous first-movement chain this reduces to k<=a_k<=sum_{i<=k} B_i (one-based). Full occupancy, north-phase refill, and disjoint vacancy/grant schedules exclude unconditional transfer. No TRAIN or intersection-specific liveness theorem is claimed.

## Verification scope
Independent scalar candidate-package replay (not production correspondence or CI): 131071 closed words through length 16; 1269658 residual snapshots; 109944 cyclic movement events through width 10 under always/period-3 service; 62496 protected CLASSIC exterior/translation cases through area 10, including 19368 wraparound cases and 68238 first-movement events. Negative controls: EEEE remains blocked; E..E first move times (1,2); lower row .N., main EE. becomes lower ..., main ENE after round one and the original rear does not move in round two; alternating vacancy/grant can be disjoint; finite blackouts increase release times. Local Lean compiler unavailable. New modules must pass repository build and axiom audit before being represented as kernel verified. General cyclic formalization and intersection service certificates remain open.
