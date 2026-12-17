# Warehouse floors on the Archimedean and Laves tilings

**Research note — 1 December 2026.** Which tiling makes the best warehouse floor? The
[warehouse note](2026-11-30-warehouse-layouts.md) answered this for squares, hexagons and
triangles. Here the question goes to every tiling of the plane by regular polygons with all
vertices alike (the 11 Archimedean tilings) and to their duals, whose cells are all congruent (the
11 Laves tilings, 8 of them new). That makes 19 distinct floors, each scored on two measures:

- **storage**: the largest share of the floor area that an accessible layout can store;
- **travel**: how much longer than a straight line a path over the open floor is (W2's detour).

As in the first note, a layout is **accessible** if its aisle cells are connected and every
storage cell touches an aisle cell. Two cells touch if they share an edge.

Status:
- **Proved:** W5 and W6 are theorems (prose proofs below); each W6 value is one LP solved by GLOP. The strip lemma gives the lower bounds
  rigorously, but each is witnessed by a CP-SAT certificate that `tests/test_tilings.py` re-checks
  exactly.
- **Computation:** the detours are numerical (validated against W2's closed forms).
- **Not done:** nothing here is formalized in Lean yet, and no novelty is claimed.

Code:
- [`warehouse/tilings.py`](../../warehouse/tilings.py) builds the floors;
- [`warehouse/optimize.py`](../../warehouse/optimize.py) holds the CP-SAT optimiser and the LP;
- [`warehouse/layout.py`](../../warehouse/layout.py) holds the W5 bound.

Sweep:
- the script is [`scripts/warehouse_tilings.py`](../../scripts/warehouse_tilings.py) (the
  optional `ortools` dependency is in `requirements-warehouse.txt`);
- the results are written to
  [`data/2026-12-01-warehouse-tilings.json`](data/2026-12-01-warehouse-tilings.json).

## 0. How many floors there are to test

| family | count | in this note |
|---|---|---|
| regular tilings | 3 | yes |
| Archimedean (regular polygons, every vertex alike) | 11, including the regular ones | yes |
| Laves (the duals: congruent cells) | 11, of which 3 are regular again | yes |
| convex pentagons that tile (Rao, 2017) | 15 families, with free parameters | Cairo, prismatic and floret only |
| convex hexagons that tile (Reinhardt, 1918) | 3 families | the regular one only |
| convex polygons with 7 or more sides that tile | 0 | — |
| k-uniform tilings, aperiodic tilings | infinitely many | no |

## 1. Building a floor from a tiling

Each Archimedean tiling is given by its vertex set modulo a lattice, with edges of length 1.

- **Derived structure.** Everything else is derived by `Tiling`:
  - edges join vertices at distance 1;
  - faces are traced by turning as far left as possible;
  - two faces are adjacent cells when they share an edge.
- **Laves duals.** The Laves dual swaps the roles. Its cells are the vertices. Each cell is the
  polygon through the centroids of the faces around its vertex, and two cells are adjacent along
  the edges.
- **Checks** (`tests/test_tilings.py`):
  - every vertex has the named configuration;
  - tile and dual areas each sum to the lattice cell;
  - Euler's V − E + F = 0 holds per period;
  - adjacency is symmetric;
  - the open-floor detours of the square and hexagonal floors match W2 (4/π and 2√3/π).

Every result below is measured by area. Equal-area cells make this the same as counting cells,
which is the W1 measure.

## 2. Theorem W5: the W1 charge bound for any cells

**Claim.** On any graph of cells with areas a, take

  ρ = min over adjacent u, v of a(v) / a(N(v) ∖ N[u]),

where N(v) is v's neighbours and N[u] = N(u) ∪ {u}. Then every accessible layout with aisle set A
and some root r ∈ A satisfies

  a(V) ≤ a(N[r]) + (a(A) − a(r)) / ρ.

So the storage area share on large floors is at most 1 − ρ. With unit areas,
1 − ρ = k/(k + 1), where k = max(deg v − 2 − |N(u) ∩ N(v)|).

*Proof.* Take a breadth-first tree of A from r. Charge each storage cell to the first aisle cell,
in breadth-first order, that touches it. This is W1's argument, which uses no property of the
lattice. Let v ≠ r be an aisle cell with parent u.

- A storage cell charged to v lies in N(v) ∖ N[u], because u comes before v.
- An aisle cell whose parent is v, at depth at least 2, also lies in N(v) ∖ N[u]. Otherwise
  breadth-first search would have reached it from u.

So every cell lies in N[r] or in N(v) ∖ N[parent v] for some aisle cell v ≠ r. Each of these
sets has area at most a(v)/ρ. ∎

On a finite patch the sets N(v) ∖ N[u] only shrink, so the bound holds there too.
`tests/test_tilings.py` checks the finite inequality on every certificate below.

## 3. Theorem W6: a linear program that sharpens W5

W5 lets every cell choose its worst parent. In a tree, the choices interact: the edges with the
largest charge often form a matching, and a tree can't take two of them in a row.

**Variables.** Work per period of the tiling. Let y_j be the share of type-j cells that are
aisle. Let x_e be the share of instances of the directed edge orbit e = (i → j) along which a
j-cell has its parent.

**Constraints.** These hold on any floor made of P whole periods, up to O(perimeter / P):

| constraint | meaning |
|---|---|
| Σ_{e → j} x_e = y_j | every aisle cell except the root has exactly one parent |
| x_e + x_ē ≤ min(y_i, y_j) | a tree edge joins two aisle cells and is used in one direction |
| Σ_{e ∈ C} (x_e + x_ē) ≤ Σ_{c ∈ C} y_c − y_{c₀}, for each cell c₀ of a cycle C | the cells C around a tiling vertex form a cycle, and a forest uses at most \|C ∩ A\| − 1 of its edges |
| 1 − y_j ≤ Σ_{i ∼ j} y_i | every storage cell touches an aisle cell |
| Σ_j a_j (1 − y_j) ≤ Σ_e x_e κ_e, with κ_{i→j} = a(N(j) ∖ N[i]) − a_j | the charge of W5, with the aisle cells subtracted |

**Claim.** The storage area share of accessible layouts on large floors is at most the maximum of
Σ_j a_j (1 − y_j) / Σ_j a_j under these constraints.

*Proof.* Count tree edges and cells per orbit on a floor of P periods; each constraint above is
then an exact inequality between counts. Instances that cross the floor's boundary change the
counts by O(perimeter). Restricting a cell's neighbours to the floor only shrinks the sets that
define κ. Divide by P. ∎

**Two-step refinement (the default, `depth=2`).** A cell that touches v's grandparent h is never
charged to v:
- a storage cell is charged to the first aisle cell that touches it, and h comes before v;
- an aisle child of v that touched h would sit at the depth of v's parent.

So the charge can run over directed two-step paths h → u → v, with
κ_{h→u→v} = a(N(v) ∖ N[u] ∖ N[h]) − a_v. Add variables z on two-step path orbits, with these
marginals:
- Σ_h z_{h→u→v} = x_{u→v};
- z_{h→u→v} ≤ x_{h→u}.

The charge becomes Σ z κ. The root's children have no grandparent, but there are at most deg(r)
of them. The same argument excludes every ancestor on a longer path (`depth=3` and beyond),
but on these tilings three steps give the same values as two.

`lp_bound` solves the program with GLOP. Two of its values agree with hand counts:
- **triakis triangular:** 1/3. The charge-1 edges form a perfect matching, so the parent of a
  charge-1 cell has charge 0, and the average charge is at most 1/2.
- **prismatic pentagonal:** 2/3. The one-step program gives 5/7. Its charge-3 edges form a
  perfect matching, so the best tree alternates charges 3 and 2, as a snake through a two-row
  band of squares. That snake's charge sets contain its grandparents, which the two-step charge
  removes, leaving 2/3.

The kite and floret floors both come out at 11/17 (GLOP reports 0.6470588…), with one step or
two.

## 4. Lemma: strip layouts give lower bounds in the plane

Take a layout on an n × m torus of lattice cells. Suppose its aisle cells are connected and
contain a closed walk that winds once around the torus along one axis.

**Claim.** The layout's storage share is attained in the plane in the limit.

*Proof.* Repeat the layout periodically.
- **Domination survives.** Every storage cell still touches an aisle cell.
- **The aisles become strips.** Each aisle component in the plane contains the lift of the
  winding walk, a path invariant under one torus period. So each component lies within bounded
  distance of a line, and all components are parallel translates at bounded spacing.
- **Joining them is cheap.** In a convex window, join consecutive strips by one path each, and
  rejoin the strip pieces that the boundary cuts off. Both cost O(perimeter) cells. ∎

A torus layout whose aisles do not wrap gives no such bound. Its lift is infinitely many finite
trees, and small tori inflate the share through W5's root term a(N[r]). The first sweep fell
into exactly this trap: it reported 0.52 for triangular cells, whose true value is 1/2. The
optimiser now requires the winding walk directly (`max_storage(..., links, wind)`). That walk is
an integer circulation on aisle edges whose lattice steps add up to the torus side.

## 5. Results

Cells are rescaled to mean area 1. Each column is defined as follows:
- **storage** is an interval:
  - its lower end is the best strip layout found (CP-SAT on strip tori, certificate in the data
    file);
  - its upper end is W6;
  - one number means the interval is closed.
- **W5** is the simpler bound.
- **detour** is the open-floor travel ratio, the mean over all directions of path length divided
  by straight-line distance.

**Equal cells** (the regular and Laves tilings):

| floor | cell | neighbours | storage | W5 | detour |
|---|---|---|---|---|---|
| hexagons (6.6.6) | regular hexagon | 6 | **2/3** | 2/3 | **1.103** |
| squares (4.4.4.4) | square | 4 | **2/3** | 2/3 | 1.272 |
| triangles (3⁶) | triangle | 3 | 1/2 | 1/2 | 1.272 |
| rhombille [3.6.3.6] | 60° rhombus | 4 | 1/2 | 1/2 | **1.103** |
| deltoidal trihexagonal [3.4.6.4] | kite | 4 | [0.611, 0.647] | 2/3 | 1.201 |
| tetrakis square [4.8.8] | right isosceles triangle | 3 | 1/2 | 1/2 | 1.273 |
| triakis triangular [3.12.12] | obtuse isosceles triangle | 3 | 1/3 | 1/2 | 1.160 |
| kisrhombille [4.6.12] | 30-60-90 triangle | 3 | 1/2 | 1/2 | 1.244 |
| prismatic pentagonal [3.3.3.4.4] | "house" pentagon | 5 | **2/3** | 3/4 | 1.168 |
| Cairo pentagonal [3.3.4.3.4] | Cairo pentagon | 5 | [0.639, 2/3] | 2/3 | 1.125 |
| floret pentagonal [3.3.3.3.6] | floret pentagon | 5 | [0.633, 0.647] | 2/3 | 1.126 |

**Mixed cells** (the 8 Archimedean tilings that are not regular). The storage share is by area:

| floor | cells | storage | W5 | detour |
|---|---|---|---|---|
| 4.6.12 | dodecagons, hexagons, squares | **[0.696, 0.831]** | 0.911 | **1.029** |
| 4.8.8 | octagons, squares | [2/3, 0.739] | 0.793 | **1.055** |
| 3.4.6.4 | hexagons, squares, triangles | [0.611, 0.715] | 0.822 | 1.117 |
| 3.12.12 | dodecagons, triangles | [0.536, 0.683] | 0.762 | 1.113 |
| 3.3.3.3.6 | hexagons, triangles | [0.571, 0.815] | 0.857 | 1.146 |
| 3.3.4.3.4 | squares, triangles | [0.558, 0.690] | 0.784 | 1.197 |
| 3.3.3.4.4 | squares, triangles | [0.564, 0.698] | 0.698 | 1.226 |
| 3.6.3.6 | hexagons, triangles | [0.563, 0.750] | 0.917 | 1.273 |

## 6. What this says

*Superseded in part.* The claims below hold for these 19 floors only. Elongated congruent
cells store more than 2/3 (see the [elongation note](2026-12-17-tiling-elongation.md)). Storage
share without an access cost does not rank floors.

- **Equal cells: none of the 11 floors stores more than 2/3, and the hexagon is the best
  compromise.**
  - The square, the hexagon and the prismatic ("house") pentagon store exactly 2/3. All but one
    of the others are proved worse:
    - the kites and florets, at most 11/17 ≈ 0.647;
    - the triakis triangles, exactly 1/3;
    - the triangle-celled floors, 1/2.
  - The Cairo pentagon is the exception: it is open, between 0.639 and 2/3.
  - On travel, the hexagon has the shortest detour of any equal-cell floor (1.103). The rhombille
    ties it numerically but stores only 1/2.
  - So for a stack grid, where every cell is one bin and bins are congruent, the hexagonal grid is
    the best floor found. Among these 11 floors, it stores the maximum, 2/3, and travels the
    shortest.
- **Mixed cells beat both measures, if cells may differ in size.**
  - 4.6.12 stores at least 0.696 of the area:
    - every dodecagon is storage;
    - the squares and hexagons are mostly aisle.
  - Its open-floor detour is 1.029, against the hexagon's 1.103.
  - 4.8.8 matches 2/3 and has a detour of 1.055.
  - The price is non-uniform cells. A dodecagon of area 3.5 is one deep storage cell reached from
    one face. That suits pallet or block storage of mixed sizes, not a grid of identical bins.
- **The extra neighbours buy travel, not storage.** This repeats W1's message on a larger family.
  Pentagon floors have five neighbours, but common neighbours eat the gain, as in W1. The large
  polygons of the mixed floors shorten paths because they offer many directions.

## 7. Next steps

- **Close the three equal-cell gaps** (kites, Cairo, florets). Options:
  - cuts on larger clusters (the upper ends);
  - wider strip searches (the lower ends). `--deep` tries every strip torus up to 8×8 periods
    and 200 cells, 60 s each. It raised the florets from 0.625 to 0.633 (a 5×2 torus) and left
    the Cairo pentagon (0.639) and the kites (0.611) where they were. The lower ends look stuck below W6, which suggests the LP, not
    the layouts, is loose.
- **Is 2/3 the ceiling for every tiling by congruent cells?** No. Congruent 1×k bricks in a
  basketweave store 1 − 1/k. See the [elongation note](2026-12-17-tiling-elongation.md) and its
  Theorem E: the aisle share is governed by A/D², not by the polygon.
- **The 15 pentagon families** have free parameters. W5 and W6 depend only on the cell graph and
  the areas, so a family with one cell graph shares one interval for every parameter value.
- **Gridlock and throughput.** Measure W3 quantities on each floor: the directed girth of
  one-way aisle nets and the narrowest cut.
- **Lean:** W5 is a statement about any finite graph and fits the existing traffic-net library.
