# Challengers to aisle racks, on one footprint

**Research note — 17 December 2026.** Which floor designs can compete with the standard
warehouse, single-depth racks along aisles? This note compares two challengers with it on the
same 40 × 40 footprint, the same fleet size and the same lift speed:

- **stack grids**: a stack of bins in every cell, robots driving on top, on hexagonal or square
  cells;
- **puzzle storage**: a conveyor in every cell, a few cells empty, bins shuffled to the ports
  without robots.

It replaces the comparisons in §7–§8 of the [elongation note](2026-12-17-tiling-elongation.md),
which used "hexagon aisle rows" as the aisle baseline. That floor, and the basketweave, are not
warehouse designs: nobody would build them. They were artefacts of the cell-shape question and
are dropped here (§7).

Status:
- **Proved (elsewhere):** W1, W2 and Theorem E, used only in §1 to say why a challenger must make
  depth cheap.
- **Checked:** `tests/test_picking.py` and `tests/test_puzzle.py` check that every floor is
  reachable from every port, that one-way lanes have no two-way pair, that rack levels multiply
  bins without digging, and that puzzle moves conserve bins.
- **Simulated:** every pick rate below. Head-to-head rows are means of seeds 0, 1 and 2; the
  spread between seeds is up to 45 picks per 1000 ticks, so differences under about 5% are not
  resolved.
- **Not done:** no calibration against a real warehouse; no cost model for robots, conveyors or
  steel; nothing in Lean. No novelty is claimed.

## 1. What a challenger has to do

Aisles cost floor. With single cells, at most 2/3 of the floor can store bins (W1); hexagons do
not raise that, they only shorten open-floor travel (W2). Deeper storage stores more: lanes k deep
reach 2k/(2k + 1) (the comb, Theorem E). But a bin behind others must be dug out, and the
simulations in the elongation note §6 price that: four-deep lanes store 35% more than single-depth
racks and pick half as fast (§3).

Racks escape the trade by going up: every level is a new face on the same aisle, and nothing is
dug. So the standard to beat is **single-depth racks, L levels high**. A challenger must store more
than racks of the same height on the same footprint without picking slower, which means making
depth cheap.

## 2. The model

All robot floors use the simulator in `warehouse/picking.py` with:
- a 40 × 40 footprint, 8 ports on the left and right edges;
- ABC slotting: 20% of bins draw 80% of picks and sit in the cheapest slots;
- the reservation controller (`simulate_reserved`), which books every trip in space and time;
- one tick per cell driven, h = 10 ticks to move one bin aside and back, and λ ticks per level
  the gripper travels;
- 3000 ticks, of which the first 1000 are warm-up; picks are reported per 1000 ticks.

The access time of a bin is `dig_time` = 2h(d − 1) + 2λc, where d − 1 bins must be moved aside and
c is the number of levels climbed each way:
- **rack** bin on level l of a lane, at depth d in the lane: c = l, since only that bin is
  lifted;
- **stack** bin at depth d from the top: c = d², since every bin above it is lifted out as well.

Puzzle storage (`warehouse/puzzle.py`) has no robots. Each tick every conveyor may pass its bin to
a side neighbour. A requested bin steps towards its port; when its next cell is full, the
nearest empty cell ("escort") is brought there. In chained mode the bins along the escort's path
all shift at once, as in GridStore; in single mode the escort moves one cell per tick. Each port
has up to 4 or 8 retrievals in flight, 32 or 64 in all, the analogue of the robot fleet. A picked
bin stays at its port. One tick is one cell moved, as for a robot.

## 3. The standard: racks

64 robots, single-depth unless stated.

| floor | bins | picks, λ = 0 | picks, λ = 2 |
|---|---|---|---|
| racks, 1 level | 988 | 974 | 908 |
| racks, 4 levels | 3952 | 996 | 805 |
| racks, 8 levels | 7904 | 988 | 718 |
| lanes 2 deep, 1 level | 1142 | 811 | — |
| lanes 4 deep, 1 level | 1330 | 481 | — |

- Levels multiply bins at no digging cost: with free lifts (λ = 0) picks do not change.
- With λ = 2 each level adds travel, so 8 levels pick 21% slower than 1.
- Deep lanes buy 16% and 35% more bins for 17% and 51% fewer picks. Going up is the cheaper way to
  store more.

Seed 0 only for the deep lanes stacked higher: 2 deep, 8 levels, λ = 2 holds 9136 bins and picks
526; 4 deep, 8 levels holds 10640 and picks 306. Both are beaten on both counts by the 8-high stack
grid below.

## 4. Challenger A: stack grids

Every cell but the ports holds a stack of H bins; robots drive on the top. Lanes are either two-way
(open floor) or one-way in alternating directions along each axis with a ring road. Same 64 robots,
same controller.

Means of three seeds, open floor:

| height | racks bins / picks | hexagonal stack grid | square stack grid |
|---|---|---|---|
| λ = 2, 1 high | 988 / 908 | 1626 / 1514 | 1592 / 1430 |
| λ = 2, 4 high | 3952 / 805 | 6504 / 1130 | 6368 / 1064 |
| λ = 2, 8 high | 7904 / 718 | 13008 / 722 | 12736 / 698 |
| λ = 0, 1 high | 988 / 974 | 1626 / 1711 | 1592 / 1584 |
| λ = 0, 4 high | 3952 / 996 | 6504 / 1318 | 6368 / 1210 |
| λ = 0, 8 high | 7904 / 988 | 13008 / 1021 | 12736 / 970 |

Findings:
- **Storage:** at every height the stack grid holds 1.65 times the bins of racks (1.61 for
  squares), because it has no aisles.
- **Picks:** it also picks faster, by 67% at height 1 and 40% at height 4 (λ = 2). Robots reach
  every cell directly, so routes are short and traffic spreads over the whole floor instead of
  one-cell aisles.
- **The lead shrinks with height.** At 8 high the picks tie (722 against 718, inside the seed
  spread). Digging grows with depth, d² for the lift and 2h(d − 1) for the bins above, while a rack
  bin is never buried. On this evidence the stack grid stays ahead on picks up to about 8 high at
  λ = 2, with 1.65 times the bins; above that racks should pick faster. That crossover is
  extrapolated, not simulated.
- **Hexagonal against square:** hexagons pick 6% faster at heights 1 and 4 and 3% at 8 (λ = 2),
  and 5–9% at λ = 0. W2 predicts open-floor paths 13% shorter over hexagons (1.10 against 1.27
  times the straight line); the gain shrinks as digging takes a larger share of each trip. The
  8-high difference is within the seed spread.
- **Lanes:** two-way open floor beats one-way lanes by up to 8% under the reservation controller
  (seed 0); at 8 high with λ = 2 they tie within 1%. That matches the aisle result in §8 of the elongation note: once trips are
  booked, one-way rules only lengthen them.

## 5. Challenger B: puzzle storage

One level, 1600 conveyor cells, seed 0 unless stated:

| empty cells | bins | chained, 32 / 64 in flight | single moves, 32 / 64 in flight |
|---|---|---|---|
| 16 | 1584 | 240 / 258 | 102 / 98 |
| 40 | 1560 | 427 / 600 | 220 / 256 |
| 80 | 1520 | 444 / 808 (3 seeds) | 234 / 424 |
| 160 | 1440 | 460 / 808 | 272 / 500 |
| 320 | 1280 | 459 / 828 | 326 / 586 |

Findings:
- **Chained moves are essential.** Moving one bin per tick halves throughput or worse.
- **About 5% empty cells is enough.** With chaining, 80 empty cells reach 808 picks; 320 add 2%.
- **Against one-level racks:** 54% more bins (1520 against 988) at 89% of the picks (808 against
  908).
- **Against the one-high stack grid:** fewer bins (1520 against 1626) and about half the picks
  (808 against 1514). In this model the stack grid beats puzzle storage on both counts.
- **Actuators:** puzzle storage needs a conveyor module in all 1600 cells; the others need 64
  robots.

## 6. Which designs are not beaten on both counts

At λ = 2 with 64 movers, a design is on the frontier if no other stores at least as many bins and
picks at least as fast. Among the designs above, only the hexagonal stack grids, 1, 4 and 8 high,
are on it. Racks 8 high come within the seed spread of the 8-high hexagonal grid on picks, with 61%
of its bins.

What the comparison leaves out, and which way each omission cuts:
- **Where dug-out bins go.** The model charges moving them aside and back; a real stack grid
  parks them on neighbouring stacks, where they may block other robots. Against the stack grid.
- **Ports.** Real stack-grid ports are lifts with their own service time; here a pick completes on
  reaching the port. For all designs alike, but stack grids pick more, so they would hit a port
  limit first.
- **Building costs.** The grid frame, the conveyor modules and the robots are not priced.
- **Aisle width.** Rack aisles here are one cell wide, the size of a bin footprint. Wider aisles
  for real rack robots would lower the racks' bins further. Against the racks.
- **Higher stacks.** Real stack grids run 16 or more high; this note stops at 8 and does not claim
  what happens above.

## 7. Withdrawn comparisons

- **Hexagon aisle rows** (every third row of hexagons an aisle) and the **basketweave** came from the
  question of which cell shape stores most. Neither is a warehouse design, and neither should have
  been a baseline. Their results stand as facts about tilings (W1, Theorem E), not about warehouses.
- §7 and §8 of the elongation note compared the hexagonal stack grid with hexagon aisle rows, one
  level high. This note replaces those comparisons with racks of the same height.

## Reproduce

```
python scripts/warehouse_challengers.py      # resumes; writes the data file below
```

Data: `docs/research/data/2026-12-17-warehouse-challengers.json`, one row per run, keyed by its
job: design, parameters, fleet and seed.
