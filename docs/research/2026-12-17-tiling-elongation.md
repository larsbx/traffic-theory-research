# Elongation, not polygon shape, sets the aisle share

**Research note — 17 December 2026.** The [tilings note](2026-12-01-warehouse-tilings.md) asked
whether 2/3 is the most any tiling by congruent cells can store. **It is not.** Congruent 1×k
bricks in a basketweave store 1 − 1/k of the floor. This note replaces the 19-tiling league table
with one theorem:

- the aisle share of any tiling by convex tiles of equal area A and diameter at most D is at least
  A/(2πD²);
- the basketweave shows that order A/D² is attained.

What matters is how elongated the cells are. Whether a cell is a square, a hexagon or a pentagon
only changes the constant.

Status:
- **Proved:** Theorem E, both halves. The proofs are on paper, below.
- **Checked:** `tests/test_polyominoes.py` checks the following:
  - the layouts in the construction, exactly;
  - the degree bound;
  - W5 on the basketweave.
- **Computed:** the exact basketweave values for k ≥ 5 come from the W6 linear program solved in
  floating point. They are not certified.
- **Not done:** nothing here is in Lean. The constant 1/(2π) is not claimed to be sharp. No
  novelty is claimed.

Code:
- [`warehouse/polyominoes.py`](../../warehouse/polyominoes.py): periodic tilings by unions of unit
  squares, which need not meet edge to edge, plus the basketweave and its layout.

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

**Theorem E.** Let Δ be the largest number of neighbours of any tile.

1. **Lower bound.** Every accessible layout has
   aisle share ≥ 1/(Δ − 1) > A/(2πD²).
2. **Sharpness.** For every k ≥ 2, the basketweave of 1×k bricks has an accessible layout with
   aisle share exactly 1/k. Its tiles have area A = k and diameter D = √(k² + 1), so
   1/k = (1 + 1/k²)·A/D².

So the infimum of (aisle share)·D²/A over all such tilings and layouts lies between 1/(2π) ≈ 0.159
and 1.

### Proof of the lower bound

*Step 1 (W5).* Take adjacent tiles u and v. The set N(v) ∖ N[u] contains at most Δ − 1 tiles,
because u itself is removed. With unit weights, ρ ≥ 1/(Δ − 1) in Theorem W5 of the tilings note.
So the storage share is at most 1 − 1/(Δ − 1).

*Step 2 (packing).* Let w be a neighbour of v. Then w touches v and has diameter at most D, so w
lies inside v ⊕ B_D, the set of points within distance D of v.

- The Δ neighbours and v itself have disjoint interiors, and each has area A.
- By Steiner's formula, area(v ⊕ B_D) = A + per(v)·D + πD².
- By Cauchy's formula, a convex set of diameter D has perimeter per(v) ≤ πD.

Hence (Δ + 1)·A ≤ A + 2πD², so Δ ≤ 2πD²/A. With Step 1, the aisle share is at least
1/(Δ − 1) > A/(2πD²). ∎

Only the areas and diameters enter the proof, so tiles of equal area need not be congruent.
Without equal areas, the bound fails. A row of 1×k bricks alternating with a row of unit squares
stores almost every tile, but only half the area.

### Proof of sharpness

**The tiling.** Divide the plane into k×k blocks coloured as a checkerboard.
- Fill each white block with k horizontal 1×k bricks.
- Fill each black block with k vertical 1×k bricks.

The bottom brick of a horizontal block runs along the whole top side of the vertical block below
it, so it touches the end of every one of that block's k bricks. Likewise, the left brick of a
vertical block touches the ends of all k bricks of the horizontal block to its left.

**The layout.** Make aisle the bottom brick of every horizontal block and the left brick of every
vertical block. That is one brick in k.

- *Domination.*
  - Every brick of a horizontal block touches the left brick of the vertical block to its right.
  - Every brick of a vertical block touches the bottom brick of the horizontal block above it.
- *Connectivity.* The chosen bricks form disjoint infinite diagonal lines. Each line steps from a
  block to the block on its right, then down, and so on. Some single storage brick touches two
  neighbouring lines, so one bridge brick per pair of neighbouring lines connects everything. In
  the plane these bridges have density zero.

So the aisle share is 1/k. `basketweave_layout(k, n)` builds the same layout on an n×n torus with
n − 1 bridges and 4n² + n − 1 aisle bricks. The tests check that it is accessible and winds
around the torus for k = 2, …, 7. ∎

## 3. The basketweave in numbers

| k | Δ | storage achieved (1 − 1/k) | W5 (1 − 1/(k + 1)) | W6 (computed) |
|---|---|---|---|---|
| 2 | 5 | 1/2 | 2/3 | 2/3 |
| 3 | 6 | 2/3 | 3/4 | 3/4 |
| 4 | 7 | 3/4 | 4/5 | 4/5 |
| 5 | 8 | 4/5 | 5/6 | **4/5** |
| 6 | 9 | 5/6 | 6/7 | **5/6** |
| 7 | 10 | 6/7 | 7/8 | **6/7** |

- **k ≥ 5:** the linear program meets the construction, so the storage share is exactly 1 − 1/k,
  up to the floating-point caveat above.
- **k = 4:** storage is at least 3/4, which already beats every tiling in the earlier note.
- **k ≤ 4:** the remaining gaps are open.

## 4. The constant

Put c = (aisle share)·D²/A. It is invariant under scaling, and Theorem E says c > 1/(2π) for every
accessible layout of every tiling. Known values:

| tiling | aisle share | D²/A | c |
|---|---|---|---|
| regular hexagons | 1/3 | 8/(3√3) | 8/(9√3) ≈ 0.513 |
| squares | 1/3 | 2 | 2/3 ≈ 0.667 |
| 1×k basketweave | 1/k | k + 1/k | 1 + 1/k² → 1 |

Round cells waste the least aisle per unit of D²/A, but elongated cells store more. The two
measures pull in opposite directions.

**Open questions.**
- What is inf c? It lies between 1/(2π) and 8/(9√3).
- Is the regular hexagon optimal?
- The 1/(2π) comes from two loose steps:
  - Step 1 ignores common neighbours, which in the hexagon cut Δ − 1 = 5 to 3;
  - Step 2 ignores that neighbours cannot fill the whole D-neighbourhood.

## 5. What this means for a warehouse

- **Elongation controls the aisle share.** A 1×k brick reached from its end is a storage lane of
  depth k. Theorem E is the familiar trade-off of lane depth against aisle space, now with a
  proof:
  - the aisle share falls like 1/k;
  - no polygon shape does better than order A/D².
- **Storage share alone cannot rank floors.** Taken alone, it says to make lanes as deep as
  possible. A real ranking needs an access cost: how many units must be moved to reach one at
  depth i, plus the space left empty in partly filled lanes (honeycombing). Neither the earlier
  notes nor this one model that cost. Any ranking of floor shapes must wait for it.
- **The earlier tables still stand as computations.** "None of the 11 floors stores more than 2/3"
  remains true of those 11. The conjecture that 2/3 holds for every tiling by congruent cells
  is false.
