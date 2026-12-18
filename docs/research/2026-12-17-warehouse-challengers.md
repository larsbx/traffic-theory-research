# Racks against stack grids, on one footprint

**Research note — 17 December 2026.** Can a stack grid store more than racks along aisles, on the
same floor, without picking slower? Both designs are simulated on one 40 × 40 footprint with the
same 64 robots, the same lift speed and the same traffic controller, from 1 to 16 levels high:

- **racks:** single-depth racks along one-cell aisles, L levels high, so every bin sits at a face;
- **square stack grid:** a stack of H bins under every cell, robots driving on the top and digging
  down, with no aisles.

Status:
- **Proved (elsewhere):** W1 and Theorem E, used in §1 to say why a challenger to racks must make
  depth cheap.
- **Checked:** `tests/test_picking.py` checks that every floor is reachable from every port, that
  rack levels multiply bins without digging, and that dynamic slotting keeps every bin and every
  stack height.
- **Simulated:** every pick rate below, means of seeds 0, 1 and 2. The spread between seeds is up
  to about 45 picks per 1000 ticks, so differences under about 5% are not resolved.
- **Not done:** no calibration against a real warehouse, no cost model, nothing in Lean. No novelty
  is claimed.

## 1. Why depth must be cheap

Aisles cost floor: with one bin per cell, at most 2/3 of the floor can store bins (W1). Deeper
storage stores more, lanes k deep reach 2k/(2k + 1) (the comb, Theorem E), but a bin behind others
must be dug out. On one level, with 64 robots:

| floor | bins | picks per 1000 ticks |
|---|---|---|
| racks, single depth | 988 | 974 |
| lanes 2 deep | 1142 | 811 |
| lanes 4 deep | 1330 | 481 |

Four-deep lanes store 35% more and pick 51% fewer. Racks avoid the trade by going up instead: every
level is a new face on the same aisle, and no bin is ever buried. A stack grid goes up too, and
also removes the aisles, but every bin below the top must be dug out.

## 2. The model

Both designs use the simulator in `warehouse/picking.py`:
- a 40 × 40 footprint, 8 ports on the left and right edges, 64 robots;
- the reservation controller (`simulate_reserved`), which books every trip in space and time, with
  a search budget of 50 000 states per attempt (a robot that cannot book retries next tick);
- one tick per cell driven, h = 10 ticks to move one bin aside, λ = 2 ticks per level climbed;
- ABC demand: 20% of bins draw 80% of picks;
- 3000 ticks, of which the first 1000 are warm-up.

Access time:
- **rack** bin on level l: 2λl, since only that bin is lifted;
- **stack** bin at depth d from the top, static slotting: 2h(d − 1) + 2λd², since the d − 1 bins
  above are lifted off and put back.

Every bin's location is known to the controller. Two ways of using that index:
- **static slotting:** fast movers start in the cheapest slots, and every bin goes back to its own
  slot;
- **dynamic slotting** (`IndexedStore`): 5% of slots are left empty; the bins above a target are
  set once onto neighbouring stacks with room, h each, and the climb is λd²; a picked bin goes back
  to the top of the stack with room nearest a port (racks: the cheapest free slot). Popular bins
  collect on top of stacks near the ports by themselves.

The trip that returns a picked bin is not simulated for either design or policy.

## 3. Results

Bins / picks per 1000 ticks, λ = 2, 64 robots, means of three seeds:

| height | racks | stack grid, static | stack grid, dynamic |
|---|---|---|---|
| 1 | 988 / 908 | 1592 / 1430 | — |
| 4 | 3952 / 805 | 6368 / 1080 | 6050 / 1131 |
| 8 | 7904 / 718 | 12736 / 700 | 12099 / 820 |
| 12 | 11856 / 679 | 19104 / 504 | 18149 / 626 |
| 16 | 15808 / 641 | 25472 / 358 | 24198 / 496 |

Racks use static slotting: dynamic slotting changes their picks by 1–3%, down, because their fast
movers already sit in the cheapest slots and nothing is buried.

## 4. Findings

- **Storage.** The stack grid holds 1.61 times the bins of racks at every height (1.53 with the 5%
  headroom of dynamic slotting), because it has no aisles.
- **Picks at low heights.** At 1 high it picks 57% faster. Robots reach every cell directly, so
  routes are short and traffic spreads over the whole floor instead of one-cell aisles.
- **Digging erodes the lead.** Each bin below the top costs 2h to move aside and back and a climb
  that grows as d². With static slotting the grid's lead falls from 57% at 1 high to 34% at 4 high, and at 8 high the two tie (700 against 718, inside the seed spread).
- **Dynamic slotting.** Using the index to let bins move raises the stack grid's picks by 5%, 17%, 24% and 39% at
  4, 8, 12 and 16 high. The deeper the stacks, the more there is to gain: popular bins stop being buried. At 8 high the dynamic grid picks 14% faster than racks (820 against 718) with 1.53 times the bins.
- **12 high.** Racks pick 8% faster (679 against 626 for the dynamic grid), in every seed (668–690 against 592–656). The grid holds 1.53 times their bins.
- **16 high.** Racks pick 29% faster (641 against 496), and the grid holds 1.53 times their bins.
- **Crossover.** The dynamic grid leads on picks at 8 high and trails at 12. Interpolating linearly between the two, the pick rates cross at about 10–11 high. Below that the grid wins on both storage and picks; above it, it trades pick rate for storage, and the price rises steeply with height (racks lose 6% from 8 to 12 high, the grid 24%).

What the model leaves out, and which way each omission cuts:
- **Return trips** for picked bins, for every design.
- **Ports** with their own service time: the stack grid picks fastest, so it would hit a port limit
  first.
- **Aisle width:** rack aisles here are one cell wide. Wider aisles for real rack robots would cost
  the racks storage.
- **Costs** of the grid frame, the racks and the robots.

## 5. Where robot time goes

Why does the grid lose its lead between 8 and 12 high? The simulator now splits every robot-tick after
warm-up into driving, at the bin (lifting, and for the grid also moving bins aside and back), waiting
on a booked route, and at a port. Racks with static slotting against the grid with dynamic slotting,
seed 0 of the sweep above (the pick rates reproduce that seed exactly):

| height | racks: drive / at bin / wait / port | grid: drive / at bin / wait / port | picks, racks / grid |
|---|---|---|---|
| 4 | 74% / 12% / 9% / 6% | 74% / 22% / 2% / 2% | 812 / 1126 |
| 8 | 72% / 14% / 11% / 4% | 55% / 40% / 3% / 2% | 716 / 828 |
| 12 | 68% / 16% / 11% / 6% | 43% / 51% / 3% / 3% | 668 / 631 |
| 16 | 69% / 18% / 11% / 3% | 35% / 59% / 3% / 3% | 650 / 512 |

- **The grid's time at the bin grows with height; racks' barely does.** From 4 to 16 high it rises
  from 22% to 59% for the grid and from 12% to 18% for racks. A rack bin costs only its climb; a
  buried stack bin also costs every bin above it.
- **Racks lose time to their aisles.** Rack robots spend 68–74% of their time driving at every
  height and 9–11% waiting on a route in the one-cell aisles; grid robots wait 2–3%, because every
  cell is road.
- **The crossover.** Between 8 and 12 high, the grid's extra time at the bin outgrows what its shorter,
  uncongested drives save. That is the mechanism behind the pick rates crossing at about 10–11 high.

Compared at equal storage instead of equal height, the two are close: the grid at 12 high stores
18 149 bins and picks 626 (three-seed mean), against 15 808 bins and 641 picks for racks 16 levels
high, so 15% more bins at 2% fewer picks, with four fewer levels.

## Reproduce

```
python scripts/warehouse_challengers.py      # §1 and height 1
python scripts/warehouse_indexed.py          # heights 4, 8, 12 and 16
python scripts/warehouse_robot_time.py       # §5
```

Data: `docs/research/data/2026-12-17-warehouse-challengers.json` and
`docs/research/data/2026-12-17-warehouse-indexed.json`, one row per run, keyed by its job; both
resume from finished runs. §5: `docs/research/data/2026-12-18-warehouse-robot-time.json`, with one
snapshot of every robot's cell and state at the first tick after warm-up.
