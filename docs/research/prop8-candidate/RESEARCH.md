# Probability bank increment after PR #56

Status: unpublished candidate. Baseline merge `35228482a31a73464fdfd4b4b7d3e85b9717a425`.
No priority or novelty assertion. The analytic proofs here are prose proofs;
Lean sources are candidates, not fresh kernel-verified results.

## Sources and scope

- [PR #56](https://github.com/larsbx/traffic-theory-research/pull/56)
- [Austin–Benjamini, arXiv:math/0607759v3](https://arxiv.org/pdf/math/0607759), pp. 1, 3–4.
- [Lanes.lean](https://github.com/larsbx/traffic-theory-research/blob/35228482a31a73464fdfd4b4b7d3e85b9717a425/formal/lean/BML/Lanes.lean), blob `47e40d1ee281dcfb4de19816a37ed61f31f2ec68`.
- [Profiles.lean](https://github.com/larsbx/traffic-theory-research/blob/35228482a31a73464fdfd4b4b7d3e85b9717a425/formal/lean/BML/Profiles.lean), blob `0fe4132bf57e8a623517fe67f29573e0e0edd073`.
- [model.py](https://github.com/larsbx/traffic-theory-research/blob/35228482a31a73464fdfd4b4b7d3e85b9717a425/bml/model.py), blob `e16900701548271b433eb81c21d6f2821a04795d`. An exact local copy is included as `scripts/model_ref.py`; the control verifies its Git blob hash before comparison.

CLASSIC moves only into a snapshot vacancy. TRAIN moves whole queues and rotates full homogeneous rings. Jam means nonempty and zero actual moves, not merely unchanged occupancy. The time coordinate counts full east-then-north rounds. All logarithms are natural.

## 1. Proposition 8

Proposition 8 uses a necessary stuck-state transverse coverage condition but provides no argument that a violation at time zero persists. East cars preserve their row, not their column; north cars preserve their column, not their row. The four balanced finite witnesses in `verification.txt` start with both kinds of transverse absence and reach a zero-movement state with neither absence. These are not asymptotic counterexamples.

There is a separate issue at the conventional interpretation n=N=L, m=floor(L log L). Let X count columns with no east cars, Y count rows with no north cars, with m of each species uniformly placed on distinct sites. For fixed j,k the mixed falling factorial moment is

E[(X)_j (Y)_k]=(L)_j(L)_k P(east avoids j specified columns, north avoids k specified rows).

The first probability is C(L²-jL,m)/C(L²,m)=L^{-j}(1+o(1)). Conditional on this event the east set is a uniform m-subset of the allowed sites. Let Z be the number of these east sites in the k specified rows. For d=ceil((log L)^2), a union bound on selected d-subsets gives P(Z>=d) <= C(kL,d)(m/(L²-jL))^d, superpolynomially small for fixed k>0. On Z<d the north avoidance probability, given the east set, is

C(L²-m-kL+Z,m)/C(L²-m,m)=L^{-k}(1+o(1))

uniformly, by taking logarithms of the falling-product ratio (the error is O(log^3 L/L)). Thus E[(X)_j(Y)_k] -> 1. The standard multivariate factorial-moment criterion gives independent Poisson(1) limits. In particular P(X=Y=0)->e^{-2}, not zero; the claimed initial absence event tends to 1-e^{-2}. At m=floor(L(log L+c)), the means are e^{-c} and the corresponding limit for coverage is exp(-2e^{-c}). The printed use of lower-case n and upper-case N is noted; the calculation is for n=N. A subcritical coupon count does not repair the temporal inference.

## 2. All-time deterministic strip certificate

Let r_y be the east count in row y and c_x the north count in column x. Both are invariant under both rules (for CLASSIC, existing `Lanes.lean`; for TRAIN, the same lane-restricted bijection argument uses TRAIN transport, not CLASSIC transport).

Assume a nonwrapping strip of k columns has c_x=0 throughout, and r_y<k for every row. In a frozen state, if an east car occupies the first column of the strip, its successor must be occupied. With north excluded, that successor is east; repeating along the strip yields k east cars in the same row, impossible. Thus the strip's first column is empty. In a nonempty frozen state an empty column forces a full north column: take the nearest nonempty column to its west. No east car can occupy that column, because its successor column is empty. Any north car there forces all its north successors occupied, hence the column is full north. This also follows from `BlockingCore.full_north_column_of_missed_column` in `Fixation.lean`.

CLASSIC: exclude a full north column initially, hence at all times by conservation. TRAIN: a full north column rotates and cannot occur in a stuck state; use `stuck_iff_classic_no_fullRing`. Therefore the strip excludes a jam at every time, not merely in the initial law. Zero population is not a jam.

`SparseStrip.lean` develops the deterministic argument using the actual `eastRowCount` and `NorthFreeColumn` and the existing profile-distance count theorem. `Train/LaneConservation.lean` develops the corresponding TRAIN transport and all-time bridge. `Prop8Witnesses.lean` supplies explicit base-three 4x4 step tables with `by decide`, not `native_decide`.

## 3. Exact finite probability inequalities

Square L, q=p/2, iid three-state law (east q, north q, vacancy 1-p). Write B=floor(L/k) and a=(1-q)^(kL). A union bound over row overflow, absence of an empty strip among B disjoint k-column strips, and the CLASSIC full-column exception gives

P(eventual jam) <= min(1, L P(Bin(L,q)>=k) + (1-a)^B + L q^L).

For TRAIN omit L q^L. No independence between row overflow and strip availability is assumed; disjoint strips are independent internally under the initial iid law. No monotonicity of jam probability is assumed.

Fixed-count law, mE and mN disjoint uniform sites, A=L²: a=C(A-kL,mN)/C(A,mN). The row count is Hypergeom(A,L,mE). The CLASSIC full-column probability is C(A-L,mN-L)/C(A,mN) per column. For two disjoint strips the joint probability of being N-free is at most a²: after avoiding one strip, the sample is uniform in a smaller universe and avoiding another strip of the same size is no more likely (falling-product factors). Thus the number of empty strips has variance <= Ba and P(no empty strip)<=1/(Ba) by Chebyshev, if a>0. Replace the iid middle term by this and the row/ring terms by their hypergeometric analogues. The bound is exact rational, capped at one; a=0 returns one. Both laws have separate exact finite controls.

## 4. Sharper explicit vanishing-density window

Put T=log L, A=log T, B0=log A, and

lambda_* = A - 2 B0 - 1 + 3 B0/A,
delta=B0/(4A), k=floor(T/(lambda_*+delta)).

For all sufficiently large L, these are positive and 1<=k<=L. Assume lambda=pL/2<=lambda_* (iid) or mE/L,mN/L<=lambda_* (fixed count). Each row count has upper tail at k bounded by (e lambda_*/k)^k: union over k sites for iid, and the same union bound using the inclusion probability (mE)_k/(L²)_k <= (mE/L²)^k for fixed count. As L grows,

log(k/(e lambda_*)) = A - 2 B0 - 1 + (4 B0+2)/A + O(B0²/A²) >= lambda_*+2 delta.

Here flooring changes log k by O(1/k). Therefore log(L P(row overflow)) <= T-k(lambda_*+2delta) <= lambda_*+delta-k delta -> -infinity.

The iid strip probability is >= exp(-lambda_* k-o(1)), since k lambda_*²/L -> 0. The fixed-count strip probability is also >= exp(-lambda_* k-o(1)): each factor is 1-kL/(L²-j) for 0<=j<mN, so the sum of logarithms differs from -k mN/L by O(k lambda_*²/L+k² lambda_*/L)=o(1). With floor(L/k) disjoint strips, the log of the expected number of empty strips is bounded below by T-log(2k)-lambda_* k-o(1) >= k delta-log(2k)-o(1) -> infinity. Independence (iid) or the variance argument (fixed count) excludes absence with probability tending to one. The CLASSIC ring exception is <= L(lambda_*/L)^L -> 0. These arguments prove vanishing eventual jam probability under both laws and both rules. They do not prove speed one.

For balanced iid, the sufficient window is

pL <= 2 log log L - 4 log log log L - 2 + 6 log log log L / log log L.

The positive final term strengthens the explicit cutoff recorded by PR #56. It is only a lower-order gain and does not change the log-log scale. No assertion is made that this is the best possible use of existing strip/capacity estimates.

## 5. Profile-only obstruction at the log L scale, including zero lanes

Here is a deterministic sufficient condition for a shared CLASSIC/TRAIN jam representative of a prescribed profile, allowing many zero rows and columns.

Choose positive integer k with L>=k, partition the cyclic index set into blocks of length k except for a final block of length k through 2k-1. Require every block to have a row with r_y>=4k and a column with c_x>=4k. Require nonnegative integral counts, max(r)+max(c)+8k<L. Let x_i,y_i be respective chosen pivot columns and rows in matching blocks. Extend periodically to integer lifts, adding L each period. Consecutive gaps in x and y are positive and <=4k. Form a staircase: run east at row y_i from x_(i-1) through x_i-1, and north at column x_i from y_i through y_(i+1)-1. The endpoints of each run are occupied by the other species. For every row y in [y_i,y_(i+1)), put its entire east quota immediately west of x_i. For every column x in [x_(i-1),x_i), put its entire north quota immediately south of y_i. Zero quotas place nothing.

Disjointness: define integer-lift target functions f(y)=x_i on [y_i,y_(i+1)) and g(x)=y_i on [x_(i-1),x_i). Both are monotone and L-periodic up to translation. Matching blocks imply |f(y)-y|<4k, |g(x)-x|<4k. If an east site is represented by x'=f(y)-a (1<=a<=r_y), then g(x')<=y. For it also to be north would require y-g(x')+b to be a multiple of L for some 1<=b<=c_(x' mod L). But this number is positive and at most 8k+max(r)+max(c)<L. Contradiction. Same-species queues have no repetitions because each count is less than L.

The quotas at pivots cover each staircase run. In every row with east cars the queue terminates at a north staircase site; in every column with north cars the queue terminates at an east staircase site. Thus every car is blocked in CLASSIC, and no homogeneous full ring exists, making the same representative jammed under TRAIN. The profile counts are exact. A universally sound never-jam certificate depending only on the two conserved vectors cannot accept such a profile: the jam representative is itself an admissible initial board.

For iid q=alpha log L/L with any fixed alpha>0, choose a fixed integer k>1/alpha. In a block of size s>=k, failure to find a pivot of count at least 4k implies the total species count is less than 4ks. This total is Bin(sL,q), and its bounded lower tail is L^{-alpha s+o(1)}. A union bound over at most 2L blocks gives failure probability o(1). For the balanced fixed-count law m=floor(alpha L log L), the same conclusion follows from the exact Hypergeom(L²,sL,m) lower tail: each bounded j probability is at most L^{-alpha s+o(1)}, using the no-hit product and a polynomial-in-log-L factor for j selected sites. The caps max(r)+max(c)+8k<L hold with high probability by union bounds on row/column tails at L/4. Consequently profile-only never-jam certificates have acceptance tending to zero at *every* positive constant multiple of the log L scale, not only where all lanes are nonempty.

In iid one can also establish obstruction at lambda=qL between 16 sqrt(log L) and O(log L): choose k=ceil(16 log L/lambda). For large L, lambda>=8k, and failure to find a pivot in a block of size s implies total below 4ks<=lambda s/2. The elementary binomial lower Chernoff bound exp(-lambda s/8) <= L^-2 and a union bound give the same conclusion. The cap remains high probability. This is a barrier for universally sound profile-only certificates, NOT a lower bound on actual random eventual-jam probability.

`frozen_profile` implements the deterministic construction with fail-closed caps and pivot checks. 256 cases include at least one zero east row and one zero north column; they test both transition rules. `ProfileObstruction.lean` proposes the kernel-facing certificate rejection interface. The general pivot construction and probability asymptotics are not yet Lean formalized.

## 6. Next proof obligation beyond profiles

A log-scale non-gridlock theorem must exploit initial positional information beyond the two invariant count vectors, or an event whose time evolution is controlled rather than simply relying on profiles. The appropriate target is an all-time bound on formation of a mixed successor-closed blocking core (CLASSIC, using `Fixation.lean` and the full-lane exception) or an actual stuck ringless state (TRAIN). A useful intermediate task is to bound probability of a space-time formation witness by a summable estimate uniform in time; finite-horizon witnesses alone cannot be extended by taking a union over infinite time. A common path-counting approach would need a proof that the witness has enough independent initial site requirements even after repeated interactions and torus wraps. This remains open in this increment.

## 7. Verification and reproduction

From this bundle:

```
python scripts/controls.py
```

NumPy is used only to replay the byte-identical pinned repository model. The independent scan, propagation oracle, exact Fraction probability computations and profile constructor are standard-library Python. The exhaustive small-grid functional-graph analysis distinguishes a moving occupancy fixed point (TRAIN full ring) from a jam. See `verification.txt` for actual outputs. No Monte Carlo convergence claim is made.

To integrate locally at the baseline, copy the four Lean source files under `formal/lean/`, then from that directory use the repository-pinned toolchain and run:

```
lake build BML.Prop8Witnesses BML.SparseStrip Train.LaneConservation BML.ProfileObstruction
lake env lean BML/Prop8Witnesses.lean
lake env lean BML/SparseStrip.lean
lake env lean Train/LaneConservation.lean
lake env lean BML/ProfileObstruction.lean
```

These commands are proposed, not observed. The repository uses Lean v4.34.1. No Lean or Lake executable is available in the working container and GitHub DNS access failed. Source access was read-only via the connected repository. A complete fresh kernel replay, integration into the root imports and axiom/CI audits are outstanding. No branch, commit, PR, or publication was created remotely.
