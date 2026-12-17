# Elongation, not polygon shape, sets the aisle share

**Research note — 17 December 2026.** The [tilings note](2026-12-01-warehouse-tilings.md) asked
whether 2/3 is the most any tiling by congruent cells can store. **It is not.** Congruent 1×k
bricks in a basketweave store 1 − 1/k of the floor. This note replaces
the 19-tiling league table with one theorem about c = (aisle share)·D²/A, for tilings by convex
tiles of equal area A and diameter at most D:

- every accessible layout has c ≥ 4/(7π + 2) ≈ 0.171, and c ≥ 1/(2 + π) ≈ 0.194 in the limit of
  thin tiles;
- the comb of 1×4 bricks has c = 17/36 ≈ 0.472. That is below the regular hexagon's 0.513 and the
  basketweave's 1 + 1/k².

What matters is how elongated the cells are. Whether a cell is a square, a hexagon or a pentagon
only changes the constant.

Status:
- **Proved:** Theorem E, both halves, and the exact storage share of the comb. The proofs are
  on paper, below.
- **Checked:** `tests/test_polyominoes.py` checks the following:
  - the comb and basketweave layouts, exactly;
  - W5 on both tilings;
  - the perimeter lemma on test shapes;
  - the two constants.
- **Computed:** the exact basketweave values for k ≥ 5 come from the W6 linear program solved in
  floating point. They are not certified.
- **Simulated:** every pick rate in §6–§8, on one 40 × 40 footprint. These are measurements of
  one robot model, not theorems.
- **Not done:** nothing here is in Lean. Neither constant is claimed to be sharp. No novelty is
  claimed.

Code:
- [`warehouse/polyominoes.py`](../../warehouse/polyominoes.py): periodic tilings by unions of unit
  squares, which need not meet edge to edge, plus the basketweave, the comb and their layouts.

## 1. Setting

- **Tilings.** A tiling of the plane by convex tiles, each of area A and diameter at most D.
  Congruent tiles are the main case.
- **Adjacency.** Two tiles are adjacent if they share a boundary segment of positive length.
  Tiles that meet only at a point are not adjacent.
- **Layouts.** A layout splits the tiles into aisle and storage. It is **accessible** if the aisle
  tiles are connected and every storage tile is adjacent to an aisle tile. These are the
  definitions of the earlier notes.
- **Shares.** The storage share s is the upper density of storage tiles. All tiles have equal
  area, so area share and tile share agree. The aisle share is 1 − s.

## 2. Theorem E

Write x = A/D² for the fatness of the tiles. Every convex set has x ≤ π/4, the disk's value.

**Theorem E.**

1. **Lower bound.** Every accessible layout has aisle share at least

   x / (min(π, 2 + 4x) + π − x).

   So c ≥ 1/(2 + π + 3x) → 1/(2 + π) ≈ 0.194 for thin tiles, and c ≥ 4/(7π + 2) ≈ 0.171 for all
   tiles. The worst case is x = (π − 2)/4.
2. **Constructions.** The comb of 1×k bricks has storage share exactly 2k/(2k + 1), so
   c = (k² + 1)/(k(2k + 1)). That is smallest at k = 4, where c = 17/36 ≈ 0.472, and it tends to
   1/2. The basketweave of the first version of this note gives 1/k, so c = 1 + 1/k².

So the infimum of c lies in [0.171, 0.472], and its thin-tile limit lies in [0.194, 1/2]. The
first version of this note had [0.159, 1].

### Proof of the lower bound

*Step 1 (W5).* With equal areas, Theorem W5 of the tilings note bounds the storage share by
1 − 1/κ, where κ is the largest size of N(v) ∖ N[u] over adjacent tiles u and v. So the aisle
share is at least 1/κ.

*Step 2 (packing).* Every tile adjacent to v touches v and has diameter at most D, so it lies in
v ⊕ B_D, the set of points within distance D of v.

- The κ tiles of N(v) ∖ N[u], together with u and v, have disjoint interiors and area A each.
- By Steiner's formula, area(v ⊕ B_D) = A + per(v)·D + πD².

Hence (κ + 2)·A ≤ A + per(v)·D + πD².

*Step 3 (perimeter).* Two bounds on per(v):

- **Cauchy:** per(v) ≤ πD.
- **Lemma:** per(v) ≤ 2D + 4A/D.
  - Let PQ be a diameter of v, and let h₁ and h₂ be the largest distances of v from the line PQ,
    one on each side.
  - The projection of v onto the line PQ is the segment PQ. So v lies in a D × (h₁ + h₂)
    rectangle, and per(v) ≤ 2D + 2(h₁ + h₂), because perimeter is monotone under inclusion of
    convex sets.
  - v contains the two triangles on PQ with apexes at those farthest points, of total area
    D(h₁ + h₂)/2 ≤ A.
  - So h₁ + h₂ ≤ 2A/D.

Combining, κ ≤ (min(π, 2 + 4x) + π)/x − 1, and aisle share ≥ 1/κ is the claim.

*The constant.* Put f(x) = min(π, 2 + 4x) + π − x.
- Below x = (π − 2)/4, f(x) = 2 + π + 3x, which increases.
- Above that point, f(x) = 2π − x, which decreases.

So f is largest at x = (π − 2)/4, where f = (7π + 2)/4. ∎

Only areas and diameters enter the proof, so tiles of equal area need not be congruent.
Without equal areas, the bound fails. A row of 1×k bricks alternating with a row of unit squares
stores almost every tile, but only half the area.

### The comb

**The tiling.** Rows of horizontal 1×k bars, each followed by two rows of vertical 1×k bricks.
The period is k × (2k + 1): one bar and 2k bricks.

**The layout.** The bars are aisle.
- *Domination.* Each bar runs along the ends of the k bricks above it and the k below it, and
  every brick touches exactly one bar.
- *Connectivity.* Each row of bars is connected end to end. Consecutive rows are joined by a
  bridge of two bricks; in the plane, one bridge per pair of rows is enough. On an n × n torus,
  `comb_layout(k, n)` uses n − 1 bridges and has n² + 2(n − 1) aisle tiles.

So the aisle share is 1/(2k + 1).

**Exactness.** Take a bar v and an adjacent bar u. Then N(v) ∖ N[u] holds v's 2k bricks and the
bar beyond v, so κ = 2k + 1. W5 gives storage ≤ 1 − 1/(2k + 1), which the layout attains. This
uses no linear program. ∎

### The basketweave

The basketweave fills k×k blocks with parallel bricks, alternating horizontal and vertical like a
checkerboard. Aisle is the bottom brick of every horizontal block and the left brick of every
vertical block.

- Each chosen brick touches every brick of a neighbouring block, so the aisle share is 1/k.
- The chosen bricks form diagonal lines, joined by single bridge bricks.
- For k ≥ 5, the floating-point linear program W6 gives exactly 1 − 1/k.
- The comb beats it because a comb bar serves bricks on both of its long sides, while a
  basketweave brick serves one.

## 3. Why the gap is still a factor of 2.4

The lower bound allows a thin hub every tile it could touch:
- the bricks along both long sides, an area of 2D², which the comb uses;
- fans of wedges at both ends, an area of πD², which no construction uses.

Wedges of area A and length D at a short end have angle 2A/D², so πD²/(2A) of them fit at each
end. Locally, then, the bound is attained.

The loss is global. The region around a thin hub that its neighbours can fill is a stadium (a
rectangle with half-disk caps). Stadiums do not tile the plane, while the comb's rectangles do.
Closing the gap needs a global argument, or a tiling that packs end-fans with little waste.

## 4. Known values of c

| tiling | aisle share | D²/A | c |
|---|---|---|---|
| comb 1×4 | 1/9 | 17/4 | **17/36 ≈ 0.472** |
| comb 1×k, k → ∞ | 1/(2k + 1) | k + 1/k | → 1/2 |
| regular hexagons | 1/3 | 8/(3√3) | 8/(9√3) ≈ 0.513 |
| squares | 1/3 | 2 | 2/3 ≈ 0.667 |
| basketweave 1×k | 1/k | k + 1/k | 1 + 1/k² |

**Open questions.**
- What is inf c? It lies in [0.171, 0.472].
- Does the optimum sit at a finite elongation? The comb's best is k = 4, not the limit k → ∞.
- Can end-fans of wedges beat the comb?

## 5. What this means for a warehouse

- **Elongation controls the aisle share.** A 1×k brick reached from its end is a storage lane of
  depth k. Theorem E is the familiar trade-off of lane depth against aisle space, now with a
  proof:
  - the aisle share falls like 1/(2k + 1) for the comb;
  - no tile shape does better than order A/D².
- **Storage share alone cannot rank floors.** Taken alone, it says to make lanes as deep as
  possible. A real ranking needs an access cost: how many units must be moved to reach one at
  depth i, plus the space left empty in partly filled lanes (honeycombing). Neither the earlier
  notes nor this one model that cost. Any ranking of floor shapes must wait for it.
- **The earlier tables still stand as computations.** "None of the 11 floors stores more than 2/3"
  remains true of those 11. The conjecture that 2/3 holds for every tiling by congruent cells
  is false.

## 6. Simulation: what lane depth costs

[`scripts/warehouse_picking.py`](../../scripts/warehouse_picking.py) runs robots picking random bins
on ten layouts of one 40 × 40 floor ([`warehouse/picking.py`](../../warehouse/picking.py), data in
[`data/2026-12-17-warehouse-picking.json`](data/2026-12-17-warehouse-picking.json)). These are
simulations, not proofs. Robots occupy one aisle unit each and pass head-on at a cost. A bin at
depth d costs 2h(d − 1) extra steps of digging, where h is the time to move one bin. Demand
follows an ABC curve, under random or ABC slotting (below).

- **Under random slotting the fleet, not congestion, sets throughput.** Picks grow nearly in
  proportion to robots up to 32 on every layout.
- **Digging cost decides the depth.**
  - At h = 1, the 1×6 comb stores 38% more than single-depth rows and loses 21% of throughput at
    32 robots.
  - At h = 10 it loses 71%.
  - The densest layout that meets a given demand moves to shallower combs as h grows or the fleet
    shrinks.
- **Hexagons tie with squares in aisle rows.** They store 1036 bins against 1014 and pick within
  6%.
- **Every basketweave is dominated.** In every setting tried, under both slotting policies, some
  comb or row layout stores at least as much and picks at least as fast. Its aisles are diagonal
  staircases joined through bridges.

**ABC slotting.** In these runs, 20% of SKUs draw 80% of picks, 30% draw 15% and 50% draw 5%.
ABC slotting gives class A the bins that are cheapest to reach: round trip from the nearest port,
plus digging. That also puts fast movers at the front of deep lanes.

- **It beats any change of layout.** One robot on rows of squares picks 29.0 per 1000 steps
  instead of 16.9, a 72% gain.
- **It allows deeper lanes.** Take 16 robots, a 10-step cost to move one bin and a demand of 200:
  - random slotting allows at most the 1×2 comb (1170 bins);
  - ABC allows the 1×4 comb (1365 bins).
- **The ports become the bottleneck.** Under ABC, 32 robots pick only 1.45 times what 16 do,
  because fast movers crowd the ports. More ports, or A items spread across them, is the next
  lever.

The comb is no longer only the extremal tiling of Theorem E: it is the family to choose from, and
its depth k is set by the digging cost and the fleet.

**Ports and cross aisles.** Under ABC slotting the fleet stopped scaling, so
[`scripts/warehouse_ports.py`](../../scripts/warehouse_ports.py) tests where the limit sits. It
varies the port count (4, 8 or 16), the cross-aisle width, and a second cross aisle on the far
side, on five layouts with 16 to 64 robots. Data:
[`data/2026-12-17-warehouse-ports.json`](data/2026-12-17-warehouse-ports.json).

- **The limit was the dead-end rows.** Each aisle row is one unit wide and open at one end only,
  so every robot enters and leaves through the same single lane. A second cross aisle makes the
  rows through-aisles. At 64 robots:
  - the 1×4 comb goes from 407 to 666 picks per 1000 steps (+63%);
  - rows of squares go from 572 to 1037 (+81%, with 8 ports).

  It costs about 2.5% of the bins.
- **More ports on one side help less.** On rows of squares at 64 robots, 16 ports give +25%. On
  the combs the gain is smaller and not monotone.
- **Small fleets prefer more ports on one side.** At 16 robots, 16 ports on one side beat ports
  split between two sides. The crossover lies between 16 and 32 robots.
- **Balancing A items across ports does nothing.** It stays within 9% of plain ABC, because
  ranking bins by distance to the nearest port already spreads them.
- **A wider single cross aisle helps hexagons but not squares.**
- **Deep lanes become feasible.** With 64 robots and a demand of 600, no layout keeps up with 4
  ports on one side. With 8 ports on two sides, the 1×4 comb does (666 picks, 1330 bins).

**One-way aisles.** [`scripts/warehouse_oneway.py`](../../scripts/warehouse_oneway.py) compares three
traffic rules on four layouts with cross aisles on both sides and 8 ports (ABC, h = 10):

- two-way aisles;
- one-way rows, alternating east and west, with two-way cross aisles;
- a one-way loop: rows as above, the left cross aisle northbound and the right one southbound.

The deciding parameter is the cost p of a head-on meeting, in steps. p = 2 models robots that
slip past each other; p = 30 a robot that must back out of a one-unit aisle. Data:
[`data/2026-12-17-warehouse-oneway.json`](data/2026-12-17-warehouse-oneway.json). Picks per 1000
steps at 64 robots:

| layout (bins) | rule | p = 2 | p = 5 | p = 10 | p = 30 |
|---|---|---|---|---|---|
| comb 1×1 (988) | two-way | **1034** | 530 | 282 | 103 |
| | rows | 777 | 554 | 328 | 129 |
| | loop | 636 | **634** | **634** | **636** |
| comb 1×2 (1142) | two-way | **962** | **560** | 300 | 104 |
| | rows | 687 | 528 | 323 | 130 |
| | loop | 541 | 537 | **527** | **390** |
| comb 1×4 (1330) | two-way | **665** | **428** | 242 | 84 |
| | rows | 403 | 389 | **268** | 101 |
| | loop | 333 | 323 | 262 | **101** |
| hexagons (1008) | two-way | **953** | 468 | 242 | 87 |
| | rows | 754 | 524 | 316 | 138 |
| | loop | 623 | **622** | **622** | **623** |

- **Two-way wins only when passing is nearly free.** At p = 2 it beats the loop by 53–100%.
- **The loop is immune to p** on single-depth rows and hexagons, where no two robots ever meet
  head-on. From p ≈ 5 it wins there; at p = 30 it picks six to seven times as much as two-way.
- **One-way rows alone gain little.** Robots still meet in the two-way cross aisles: at p = 30,
  rows give 129 against two-way's 103 on comb 1×1, and the loop 636.
- **Deep lanes block one-way aisles.** A robot digging at depth 4 holds its aisle unit for up to
  61 steps, and everyone behind it waits. On the 1×4 comb the loop never pulls clearly ahead.
  In the deeper combs a few aisle units also stay two-way (cross-aisle ends beyond the outer rows,
  filler at the top edge), which is why the 1×2 loop still drops at p = 30.

So one-way traffic is a choice about robots, not floors: if robots cannot pass in an aisle, run
the full loop with single-depth or shallow lanes; if they can, keep aisles two-way.

**Passing bays.** A robot digging out a bin at depth 4 holds its aisle unit for up to 61 steps.
A *passing bay* turns a run of storage units directly beside the aisle row into a second lane, so
robots can go round; a robot blocked by a busy one re-plans round it when the extra distance is
less than the busy robot's remaining time (`bays`, `bay_len` and `detour` in
[`warehouse/picking.py`](../../warehouse/picking.py)). Each bay unit costs one bin, and the lanes
behind it become one bin shallower, dug from the bay. A bay of length L lets robots pass a busy
robot at any of the L − 2 bar units inside it.
[`scripts/warehouse_bays.py`](../../scripts/warehouse_bays.py) sweeps combs 1×2 to 1×4, the three
traffic rules, bays every 8 columns (3 or 6 long) or every 12 (10 long), passing costs 2, 10, 30,
and 32 or 64 robots. Data: [`data/2026-12-17-warehouse-bays.json`](data/2026-12-17-warehouse-bays.json).

Picks per 1000 steps (bins), 64 robots, head-on passing cost 2:

| layout | two-way | one-way rows | one-way loop |
|---|---|---|---|
| comb 1×2 (1142) | 962 | 687 | 541 |
| comb 1×3 (1253) | 831 | 544 | 394 |
| comb 1×4 (1330) | 665 | 403 | 333 |
| comb 1×4, bays every 12, 10 long (1180) | 782 | 561 | 480 |

- **Bays work where diggers are the bottleneck.** On the 1×4 comb they lift picks by 18% in
  two-way aisles, 39% with one-way rows and 44% in the loop, for 11% of the bins.
- **A shallower comb does the same.** The 1×4 comb with long bays stores 1180 bins; the 1×2 comb
  stores 1142 and picks more under every traffic rule. Across all settings, bays fill in Pareto
  points between lane depths but never lift the frontier above the line joining them.
- **When passing is costly, bays do nothing.** At cost 30 the loss comes from head-on meetings,
  not digging. In the loop they sit on the short two-way ends of the cross aisles beside the
  outermost ports (for the 1×4 comb, about 100 swaps per run, all at x = 0, y = 5 to 8). In
  two-way aisles bays can even hurt: at cost 10, 64 robots on the 1×4 comb fall from 242 to
  between 91 and 176, because robots going round meet head-on inside the bay.

So bays are a fine-tuning knob, not a design lever. The open lever for robots that cannot pass is
the loop's two-way ends by the outer ports.

**A loop round the whole floor.** The cross-aisle loop leaves the ends of the cross aisles
two-way beyond the outermost rows, and those ends hold ports. The *perimeter loop*
(`oneway="perimeter"`) closes the circuit round the edge of the floor:

- the top row becomes an eastbound aisle and the bottom bar runs west;
- the left cross aisle runs north and the right one south, over their full height;
- the bars between alternate.

Every aisle unit is then one-way (a test checks this on all depths, with and without bays), so
without bays no two robots can meet head-on. The sweep
[`scripts/warehouse_perimeter.py`](../../scripts/warehouse_perimeter.py) records zero head-on
meetings in every such run, and throughput identical at every passing cost. Data:
[`data/2026-12-17-warehouse-perimeter.json`](data/2026-12-17-warehouse-perimeter.json).
Picks per 1000 steps, 64 robots, head-on passing cost 30 (bins in brackets):

| layout | two-way | cross-aisle loop | perimeter loop |
|---|---|---|---|
| comb 1×1 | 103 (988) | 636 (988) | 637 (988) |
| comb 1×2 | 104 (1142) | 390 (1142) | **558** (1178) |
| comb 1×3 | 89 (1253) | 180 (1253) | **458** (1254) |
| comb 1×4 | 84 (1330) | 101 (1330) | **338** (1292) |
| comb 1×4, long bays | 55 (1180) | 102 (1180) | **431** (1142) |

- **The two-way ends were the whole problem.** The 1×1 comb has bars at both edges, so its old
  loop had no two-way ends and nothing changes. On the deeper combs the perimeter gains 1.4× to
  3.3×.
- **Bins barely move.** The new top row replaces the ragged aisle fragments that the bounded
  floor already left along its top edge: +36 bins on the 1×2 comb, −38 on the 1×4.
- **Lane depth is now a clean trade-off** for robots that cannot pass: 988 → 1178 → 1254 → 1292
  bins against 637 → 558 → 458 → 338 picks. With bays, robots can again meet head-on between a
  bar and its bay (up to about 200 meetings per run on the 1×4 comb), but the bays still add 28%
  there.
- **Two-way aisles still win when passing is cheap:** at cost 2 they pick 962 on the 1×2 comb
  against 558 round the perimeter.

So, for robots that cannot pass each other, run one loop round the whole floor and choose the lane
depth from the demand. For robots that can, keep the aisles two-way.

**The perimeter loop on hexagons.** `hex_floor(oneway="perimeter")` runs the same circuit: bottom
aisle row west, top row east (made aisle if it is not an aisle row already), cross aisles one-way
over their full height. On hexagons every link between neighbouring aisle cells, diagonal ones
included, is then one-way; the tests check this at heights 43 and 41. It gains almost nothing
there:

| hexagon floor, 64 robots, passing cost 30 | two-way | cross-aisle loop | perimeter loop |
|---|---|---|---|
| 43 rows (1008 bins) | 87 | 623 | 623 |
| 42 rows (973; 972 round the perimeter) | 95 | 601 | 610 |
| 41 rows (972; 936 round the perimeter) | 82 | 621 | 613 |

Hexagon cells are single-depth, so no robot blocks an aisle for long, and the old loop's two-way
ends saw at most a few dozen head-on meetings per run. As with single-depth rows of squares, the
perimeter is a guarantee (no head-on meetings at all) rather than a gain. It matters where lanes
are deep.

## 7. The hexagonal stack grid, simulated

> **Superseded.** This section and §8 compare the stack grid with hexagon aisle rows one level high, which is not a
> warehouse design. The [challengers note](2026-12-17-warehouse-challengers.md) compares it with racks of the same height.

Everything above, including the "hexagons" floor, keeps robots on the floor: `hex_floor` is
*hexagon aisle rows*, every third row of hexagons an aisle, the rows between storage. The
hexagonal stack grid of the earlier note (W3, W4) is a different system, and until now it had not
been simulated. `hex_stack_grid` in [`warehouse/picking.py`](../../warehouse/picking.py) models it
in the same robot model:

- every cell of a 38 × 43 grid of hexagons of area 1 is a stack of H bins, except the 8 ports;
- robots drive on top, one per cell;
- each line of cells along each of the three axes is one-way, neighbouring lines alternate, and a
  one-way ring road runs round the edge;
- a bin at depth d in its stack costs 2h(d − 1) ticks of digging, exactly like a lane.

Tests check that the lanes reach every cell from every port and back, that no two cells are linked
both ways (so robots never meet head-on), that all six directions occur, and that deeper stacks
cost time. [`scripts/warehouse_stackgrid.py`](../../scripts/warehouse_stackgrid.py) runs it with
ABC slotting, h = 10 and detours. Data:
[`data/2026-12-17-warehouse-stackgrid.json`](data/2026-12-17-warehouse-stackgrid.json).

| stack height H | bins | picks per 1000 steps, 32 robots | 64 robots |
|---|---|---|---|
| 1 | 1626 | 766 | 1480 |
| 2 | 3252 | 716 | 1381 |
| 4 | 6504 | 611 | 1178 |
| 8 | 13008 | 482 | 937 |
| 16 | 26016 | 332 | 640 |

The best aisle floors on the same footprint, with 64 robots: round the perimeter loop when
head-on meetings cost 30 steps, single-depth rows of squares pick 637 with 988 bins. With two-way
aisles and meetings costing only 2, they pick 1034.

- **Robots on top win on both counts.** One-bin stacks store 1.6 times as much as single-depth
  aisle rows and pick 2.3 times as fast when robots cannot pass. Even 16-bin stacks, storing 26
  times as much, pick as fast as the best aisle floor.
- **Why:** robots move in six directions over every cell, so routes are nearly straight and fast
  movers sit right by the ports; aisle robots must reach a bin's face through a narrow aisle and
  queue there. Throughput stays nearly proportional to the fleet (766 → 1480 for 32 → 64 robots
  at H = 1), so congestion barely bites.
- **No head-on meetings, ever,** and no passing bays needed: a robot stopped behind one that is
  digging goes round it through the neighbouring lanes (about 2000 detours per run at H = 4).

Caveats. The comparison is generous to the stack grid in two ways the model leaves out: lifting a
bin up the stack takes time that grows with H, and the bins dug out have to be put somewhere
(other stack tops). Aisle floors could also be racked several levels high, which this model does
not consider. The earlier note found that the smallest gridlock on these lanes is a loop of 3
robots, so a real system needs a reservation controller; here a robot blocked for 15 steps simply
takes any free legal move, which was enough to avoid gridlock in every run.

## 8. Lift time and a reservation controller

Section 7 left out two things that favour the stack grid: lift time and a controller that rules out
gridlock. [`scripts/warehouse_controller.py`](../../scripts/warehouse_controller.py) adds both.
Data: [`data/2026-12-17-warehouse-controller.json`](data/2026-12-17-warehouse-controller.json),
3000 ticks, one seed. These are simulations, not proofs.

- **Lift.** A bin at depth d in a stack costs dig_time(d) = 2h(d − 1) + 2λd² ticks: moving the d − 1
  bins above it out and back, plus lifting it and lowering it again at λ ticks per unit of height
  squared. λ = 0 is the model of §7.
- **Reservation controller** (`simulate_reserved`). An idle robot at a port books its whole trip
  before it starts: the earliest route to its bin by A* over (cell, tick), the dig at the bin, and
  a route back to the nearest port. A booked cell-tick, or a swap with a booked move, is never
  used. A robot that cannot book waits a tick and tries again. Ports are not booked.
  Reservations make head-on meetings impossible, so the passing cost no longer matters. Tests
  check that no two robots share a cell at a tick, that every move is a legal step, and that no
  swaps happen.

Picks per 1000 ticks, 64 robots (32 robots in brackets), h = 10, ABC slotting, 8 ports:

| floor | bins | local rules, λ = 0 | reserved, λ = 0 | local, λ = 2 | reserved, λ = 2 |
|---|---|---|---|---|---|
| stack grid, H = 1 | 1626 | 1507 (761) | 1636 (823) | 1325 (691) | 1450 (735) |
| stack grid, H = 4 | 6504 | 1190 (619) | 1276 (647) | 1047 (540) | 1088 (561) |
| stack grid, H = 16 | 26016 | 644 (337) | 659 (334) | 354 (179) | not yet run |

Aisle floors under the reservation controller (no lift: bins sit at floor level):

| floor | two-way: bins, picks | perimeter loop: bins, picks |
|---|---|---|
| comb 1×1 | 988, 990 (654) | 988, 647 (326) |
| comb 1×2 | 1142, 810 (573) | 1178, 550 (289) |
| comb 1×4 | 1330, 486 (401) | 1292, 317 (233) |
| hexagon aisle rows | 1008, 1058 (665) | 1008, 627 (320) |

- **Two-way aisles win under reservations, on every floor.** With head-on meetings planned away,
  two-way aisles keep their shorter routes: 990 against 647 on single-depth rows, 1058 against 627
  on hexagon aisle rows. So the one-way rule of §6 is a remedy for robots that decide locally and
  pay heavily to pass, not a property of the floor. Under local rules with passing cost 30, the
  same two-way floor picks 103.
- **The controller adds 3–9% on the stack grid** over local rules with detours, except at H = 16
  without lift, where both pick about 650. Local rules never gridlocked in these runs either (the
  last quarter of each run holds a quarter of its picks), so the controller's value here is a
  guarantee, not throughput.
- **Lift moves the comparison.** With λ = 2:
  - 1-bin stacks still pick 1.4 times as fast as the best aisle floor under the same controller
    (1450 against 1058), with 1.6 times the bins;
  - 4-bin stacks match it (1088 against 1058) with 6.5 times the bins;
  - 16-bin stacks under local rules fall to 354, a third of it, with 26 times the bins (the
    reserved run is still pending).

  So stack height is a storage–throughput dial, like lane depth, and lift time sets its slope.

**What the comparison still leaves out.** The aisle floors are one level high; racked several
levels, they would need the same lift term and store more. Dug-out bins are returned to their
stack rather than put away elsewhere. One seed per point. The controller books trips one robot
at a time in order of readiness; it is not claimed optimal, and that it never stalls is observed,
not proved.
