# Warehouse floors: square, hexagonal and triangular cells, aisles and stacks

**Research note — 30 November 2026.** A warehouse floor is a patch of cells, each either *aisle*
(robots drive on it) or *storage* (a rack or a stack). This note asks how the cell shape and the
split between aisle and storage limit three things: how much of the floor can hold goods, how
far robots travel, and how much traffic the aisles carry before they jam. It closes with a model
of when stacking deeper beats adding aisles.

W1, W2 and W3 have complete prose proofs. W1 is checked exhaustively on small floors and against
exact CP-SAT optima. W2 is checked numerically, and W3's least-gridlock statement is the traffic-net
blocker-cycle theorem applied to aisle networks. The layout comparison (§5) is computation and W4
(§6) is a model. Nothing here is formalized in Lean yet, and no novelty is claimed.

Code: [`warehouse/`](../../warehouse). Tests: [`tests/test_warehouse.py`](../../tests/test_warehouse.py).
Comparison: [`scripts/warehouse_layouts.py`](../../scripts/warehouse_layouts.py) →
[`data/2026-11-30-warehouse-layouts.json`](data/2026-11-30-warehouse-layouts.json).

## 0. The floors

Every cell has area 1, so the three floors compare like for like.

| floor | cells | neighbours Δ | common neighbours t of two adjacent cells | k = Δ − 2 − t |
|---|---|---|---|---|
| square | squares | 4 | 0 | 2 |
| hex | hexagons (a triangular lattice of centres) | 6 | 2 | 2 |
| tri | triangles (a honeycomb of centres) | 3 | 0 | 1 |

A layout is **accessible** if its aisle cells are connected and every storage cell touches an
aisle cell. Robots enter a storage cell's rack from an adjacent aisle cell.

## 1. Theorem W1: storage density depends on k, not on the number of neighbours

**Claim.** On any finite patch of these floors, an accessible layout with |A| aisle cells has at
most k·(|A| − 1) + Δ storage cells. So the storage share is at most k/(k + 1) asymptotically:
**2/3 on square and on hexagonal floors, and 1/2 on triangular floors.** Parallel aisle rows every
k + 1 rows, joined by one connector column, approach these values.

*Proof.* Take a breadth-first tree of the aisle cells from a root r, and charge each storage cell s
to the first aisle cell in breadth-first order that touches it.

- Let s be charged to v ≠ r, with parent u. Then s does not touch u, since u comes earlier. So s
  lies in N(v) ∖ N[u].
- N(v) contains u and the t common neighbours of u and v. So N(v) ∖ N[u] has at most Δ − 1 − t
  cells, and on a patch it can only lose cells.
- Some of those cells are aisle. Let w be an aisle cell at depth d ≥ 2 with parent v and grandparent
  u. Then w does not touch u, or breadth-first search would have put w at depth d − 1. So w lies in
  N(v) ∖ N[u].
- Every aisle cell except the root and its children is counted this way at its parent. So the
  aisle cells found in these sets number at least |A| − 1 − c, where c is the number of the root's
  children.
- The root takes at most Δ − c storage cells.

Hence |S| ≤ (Δ − c) + (Δ − 1 − t)(|A| − 1) − (|A| − 1 − c) = k(|A| − 1) + Δ. ∎

**Consequence.** Hexagonal cells have six neighbours, but two of them are shared with the
previous aisle cell, so an aisle cell reaches no more new storage than on a square floor.
Triangular cells are strictly worse. The extra neighbours of a hexagon buy travel (W2), not
density.

**Checks.** The bound holds for every accessible layout of the 3×3 and 4×3 square floors, the
4×3 and 3×4 hexagonal floors and the 4×3 and 3×4 triangular floors, all enumerated. CP-SAT
reproduces the exhaustive optimum on each of them (`warehouse/optimize.py`). On tori, the best
CP-SAT solutions after 60 s give the following storage shares:

| torus | 6×6 | 8×8 | 10×10 | 12×12 |
|---|---|---|---|---|
| square | 0.611 | 0.625 | — | 0.632 |
| hex | 0.694 | 0.688 | 0.670 | 0.667 |
| tri | 0.500 (proved optimal) | 0.500 | 0.490 | 0.500 |

The square torus 9×9 gives 0.630. The 0.694 on the 6×6 hexagonal torus is the +Δ constant at
small size; the bound there is 26, against 25 found.

## 2. Theorem W2: hexagonal cells shorten open-floor travel by a factor √3/2

**Claim.** On an open floor (every cell aisle), the shortest robot path to a far target is, on
average over directions, longer than the straight line by the factor 4/π ≈ 1.273 on square cells,
2√3/π ≈ 1.103 on hexagonal cells, and 4/π on triangular cells. At equal cell area, hexagonal
floors therefore cut mean open-floor travel by the factor √3/2 ≈ 0.866.

*Proof.* At large distance, path length on a lattice approaches the norm whose unit ball is the
hull of the step vectors.

- **Square cells:** the norm is |cos θ| + |sin θ|, with mean 4/π over directions.
- **Hexagonal cells:** a displacement at angle θ ∈ [0, π/3] between two step directions has path
  length cos θ + sin θ/√3, and the mean over [0, π/3] is (3/π)(√3/2 + 1/(2√3)) = 2√3/π.
- **Triangular cells:** two steps of length b realise one step of a triangular lattice of spacing
  √3b, so the factor is (2/√3)·(2√3/π) = 4/π.

The factors are ratios to the straight line, so the cell-size normalisation cancels. ∎

**Check.** The measured mean ratios on 60×60 open floors are 1.273, 1.103 and 1.272. From a dock
at the middle of one edge of a 60×61 floor, mean open-floor travel is 45.0 on square cells, 37.7
on hexagonal cells and 55.3 on triangular cells. Hexagonal travel is 16% lower from that dock,
more than the 13% of the asymptotic factor, because a hexagonal floor of the same cell count is a
little squatter.

**The advantage needs open floor.** Once robots are confined to parallel aisles, the extra
directions are unused, and hexagonal floors become slightly worse than square ones (94.5 against
89.9 with one connector column; §5).

## 3. Theorem W3: what single-lane aisles carry, and when they jam

**Cut bound.** A cell entered in one tick cannot be entered in the next, because it is occupied
when the next tick's vacancy is read. So every robot crossing a cut of the floor passes through
an aisle cell of the cut that admits at most one robot per two ticks. Throughput across a cut is
at most half its number of lanes per tick. A dense layout with c connector columns between aisle
rows has c lanes across every horizontal cut.

**Least gridlock is the shortest one-way loop.** Let robots move on single-lane aisle cells, each
following its own route along an aisle digraph D, under the vacancy rule. In a gridlock, each
robot's next cell is a D-successor of its cell and is occupied. Following blockers is then a
closed walk in D through occupied cells (the traffic-net theorem `stuck_blocker_cycle`), so a
gridlock has at least as many robots as the shortest directed cycle of D. Filling a shortest
directed cycle, each robot routed along it, is a gridlock. **So the least gridlock equals the
directed girth of D.**

- **Two-way single-lane aisles** have girth 2: two robots meeting head-on gridlock.
- **A one-way network** must be strongly connected for robots to reach the dock and return. Its
  girth is the shortest loop of aisles: the wider apart the connectors, the larger the girth and
  the longer the round trips.

## 4. Theorem W1 meets W3: density forces a small cut

A layout that reaches the density bound of W1 has a tree-like aisle network with few cross
connections. On a floor W cells wide, each connector column costs about one cell in k + 1 per row
it crosses, so with c connectors the storage share is about (k/(k + 1))(1 − c/W). Throughput across
a horizontal cut is at most c/2 per tick. Density and cross-traffic capacity are therefore
directly in tension, one connector at a time.

## 5. Computation: the trade-offs on a 60×61 floor

Parallel aisles at the densest spacing (k + 1), the dock at the middle of the bottom edge. One-way
versions run the bottom row east, alternate the rows, and alternate the connectors south and
north. Only even connector counts gave a strongly connected one-way network.

| floor | connectors | storage | mean travel | worst travel | lanes | one-way least gridlock | round trip, two-way | round trip, one-way |
|---|---|---|---|---|---|---|---|---|
| square | 1 | 0.645 | 89.9 | 150 | 1 | — | — | — |
| square | 2 | 0.634 | 74.7 | 120 | 2 | 124 | 149.4 | 236.7 |
| square | 3 | 0.623 | 45.7 | 90 | 3 | — | 91.4 | — |
| square | 4 | 0.612 | 48.7 | 90 | 4 | 44 | 97.5 | 199.5 |
| square | 6 | 0.590 | 46.7 | 90 | 6 | 28 | 93.4 | 117.5 |
| hex | 2 | 0.634 | 78.7 | 127 | 2 | 124 | 157.4 | 254.3 |
| hex | 4 | 0.612 | 50.8 | 95 | 4 | 44 | 101.6 | 214.3 |
| hex | 6 | 0.590 | 48.2 | 93 | 6 | 28 | 96.4 | 126.1 |
| tri | 1 | 0.475 | 104.1 | 182 | 1 | — | — | — |
| tri | 3 | 0.443 | 66.1 | 129 | 3 | — | — | — |

What the table shows:

- **Connectors.** Going from one connector to three halves mean travel and triples the lanes, at a
  cost of 2.2 points of storage. Beyond three connectors travel no longer improves; only the lanes
  grow.
- **One-way aisles** remove two-robot gridlock. The least gridlock is 124 robots with two
  connectors, against 2 for two-way aisles. The price is round trips 58% longer (two
  connectors) or 26% longer (six connectors).
- **Hexagonal cells** do not help a parallel-aisle warehouse: their travel is 3–5% longer than on
  square cells at the same storage share.
- **Triangular cells** are dominated: less storage and longer travel.

## 6. Model W4: when to stack rather than build aisles

Not a theorem. Compare N bins in racks of height H on the best square aisle layout (storage share
f = 0.623, three connectors, every bin directly reachable) with stacks of height H filling the
whole floor, served by robots driving on top. A random bin in a stack lies under (H − 1)/2 others
on average, and moving one costs τ cell-times. Mean travel scales as c·√area, with c measured
on the 60×61 floor: c_A = 0.750 for the aisle layout, c_S = 0.738 for an open square top and
0.617 for an open hexagonal top.

Per retrieval, out and back, the two options take

> aisles: 2·c_A·√(N/(fH)),  stacks: 2·c_S·√(N/H) + τ(H − 1)/2.

So **stacks retrieve faster exactly when τ(H − 1)√H < 4(c_A/√f − c_S)·√N.** The constant
4(c_A/√f − c_S) is 0.85 for a square top and 1.33 for a hexagonal top. Stacks always use 38% less
floor.

| bins | height | τ | aisles | stacks, square top | stacks, hex top |
|---|---|---|---|---|---|
| 10⁴ | 4 | 1 | 95.7 | 75.9 | 63.8 |
| 10⁴ | 4 | 20 | 95.7 | 104.4 | 92.3 |
| 10⁴ | 16 | 1 | 47.9 | 44.7 | 38.6 |
| 10⁴ | 16 | 20 | 47.9 | 187.2 | 181.1 |
| 10⁶ | 8 | 1 | 677.0 | 529.6 | 443.7 |
| 10⁶ | 16 | 20 | 478.7 | 522.0 | 461.3 |

The rule of thumb that follows:

- **Aisles are preferred** when digging is slow (large τ), stacks are tall, or the inventory is
  small: digging cost grows like τH while the travel saved grows only like √(N/H).
- **Stacks are preferred** for large inventories, short stacks and fast digging, and wherever
  floor is expensive.
- **The open top of a stack grid** is also where hexagonal cells pay off, because robots there
  move in every direction (W2). It also has the most lanes, every column of the floor. On a torus
  its gridlock structure is BML's: with all rows one way and all columns one way, the least
  gridlock is min(W, H) (Theorem G1, proved in Lean). A bounded floor needs its own analysis.

The model ignores popularity-sorted stacks, which cut digging well below (H − 1)/2, lift time in
racks, and congestion. Each of these moves the crossover, and each can be added.

## 7. Next steps

- **Other tilings:** done in the
  [follow-up note on the Archimedean and Laves tilings](2026-12-01-warehouse-tilings.md), which
  extends W1 to any cells (W5) and sharpens it with a linear program (W6).

- **Lean:** W1 as a graph theorem (breadth-first tree charging), and W3 as an instance of the
  traffic net once robots may follow individual routes. The current net requires that routes of
  one class never merge.
- **Aisles along the hexagonal directions:** fishbone and chevron layouts that let travel use the
  60° directions while keeping close to the 2/3 density bound.
- **Simulation of robot fleets** with destinations, to replace the cut bound by measured
  throughput and to locate the jamming density of each layout.
- **Popularity-sorted stacks** in W4.
