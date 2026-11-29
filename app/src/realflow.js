// Theorems for real traffic flow: results that drop the lattice model's idealisations.
// Proofs: docs/research/2026-11-24-real-traffic-theorems.md.
//
//   trapSet          R2: permanent gridlock when drivers may re-route (OR-model deadlock)
//   safeCells        R2: rank certificates for freely re-routing cars, with no box rule
//   jamGirthMetres   R1: minimum gridlock size from physical loop length and jam spacing
//   keptClearVehicles R1′: the same with kept-clear junction boxes subtracted (SUMO test)
//   closureTimeBound R3: earliest time a loop can lock, from mass conservation
//   mfdEnvelope      R5: Little's law + speed limit + cut capacity bound network flow
//   realBounds       R1–R4 for one map and law, as the app and /api/analyze show them
import { turnOptions, EXIT, aheadOf, CLASSIC, DEFAULTS } from './sim.js';
import { jamGraph, shortestCycle, throughputBound } from './structure.js';

/** Options of car k, each as the list of cells that must be free for that move. Re-routing drivers
 * may take any legal option from their current lane, unless committed through a junction box;
 * committed drivers have one option. Under the box rule, entering a junction from outside also
 * needs the committed path through the box free (sim.boxClear). */
const optionsOf = (net, s, k, opts, reroute) => {
  const [pos, committed] = [s.pos[k], s.next[k]];
  const entersBox = opts.box && committed >= 0 && net.junction[committed] && !net.junction[pos];
  const need = (dest) => (dest === EXIT ? [] : [dest]);
  const current = entersBox ? [committed, ...aheadOf(s, k).filter((c) => c >= 0)] : need(committed);
  if (!reroute || s.aheadLen[k] || s.species[k]) return [current];
  // Planning can depend on the preceding heading. The committed move remains
  // available even when it is absent from the heading-free re-routing menu.
  const alternatives = turnOptions(net, pos, s.prev[k], opts).cells;
  return [current, ...alternatives.filter((c) => c !== committed).map(need)];
};

/** Project required cells to their current occupants. Temporary breakdowns,
 * red lights and contention can delay a move but do not remove it from this menu. */
export const trapInput = (net, s, opts, { reroute = false } = {}) => {
  const rules = { ...DEFAULTS, ...opts };
  const cars = [...s.pos.keys()].filter((k) => s.pos[k] >= 0);
  const menus = Array.from({ length: s.pos.length }, () => []);
  for (const k of cars)
    menus[k] = optionsOf(net, s, k, rules, reroute).map((need) => need.map((c) => s.occ[c]).filter((j) => j >= 0));
  return { cars, menus };
};

/** Greatest set whose members have a blocker for every option. A car with
 * zero options stays in the set. EXIT or a vacant option has zero blockers and
 * deletes that car. Each changing pass deletes at least one candidate. */
export const greatestTrap = ({ cars, menus }) => {
  const inS = new Uint8Array(menus.length);
  for (const k of cars) inS[k] = 1;
  for (let changed = true; changed;) {
    changed = false;
    for (const k of cars)
      if (inS[k] && menus[k].some((blockers) => blockers.every((j) => !inS[j]))) {
        inS[k] = 0;
        changed = true;
      }
  }
  return inS;
};

/** Under CLASSIC a trap remains immobile if stationary cars keep their
 * positions and their actual moves stay within the snapshot menus. */
export const trapSet = (net, s, opts, routing) => greatestTrap(trapInput(net, s, opts, routing));

/** One authoritative turn menu per legal arrival. The unknown-heading case
 * includes spawn and initialization with no in-lane. Include it also for
 * isolated roads so coverage does not rely on an empty arrival list. */
export const safeCellTurnTable = (net, opts) => {
  const rules = { ...DEFAULTS, ...opts };
  if (rules.box) throw new Error('safeCells: the safe-cell theorem assumes no box rule');
  if (rules.rule !== CLASSIC) throw new Error('safeCells: the safe-cell theorem assumes CLASSIC');
  const spawn = new Set(net.entries);
  return Array.from(net.road, (road, c) => {
    if (!road) return null;
    const arrivals = [...new Set(net.inList.subarray(net.inStart[c], net.inStart[c + 1]))];
    if (!arrivals.length || spawn.has(c) || !net.entries.length) arrivals.push(-1);
    return arrivals.map((prev) => ({ prev, cells: turnOptions(net, c, prev, rules).cells }));
  });
};

/** Construct a rank per safe cell. Ranks strictly decrease along one
 * witnessed move for every arrival, starting with actual map exits. */
export const safeCellRanks = (table) => {
  const ranks = Array(table.length).fill(null);
  for (let changed = true; changed;) {
    changed = false;
    for (const [c, arrivals] of table.entries()) {
      if (!arrivals || ranks[c] !== null) continue;
      const witness = arrivals.map(({ cells }) => cells.find((q) => q === EXIT || ranks[q] != null));
      if (witness.includes(undefined)) continue;
      ranks[c] = witness.reduce((r, q) => (q === EXIT ? r : Math.max(r, ranks[q] + 1)), 0);
      changed = true;
    }
  }
  return ranks;
};

/** Verify the least-fixed-point certificate against the supplied network.
 * A rank needs a strict descent witness for every arrival. An unranked road
 * needs one arrival with neither an exit nor any ranked destination. */
export const checkSafeCellRanks = (table, ranks) => {
  if (!Array.isArray(ranks) || ranks.length !== table.length) return false;
  return table.every((arrivals, c) => {
    const rank = ranks[c];
    if (!arrivals) return rank === null;
    if (!arrivals.length) return false;
    if (rank === null)
      return arrivals.some(({ cells }) => cells.every((q) => q !== EXIT && ranks[q] === null));
    return Number.isSafeInteger(rank) && rank >= 0 &&
      arrivals.every(({ cells }) => cells.some((q) => q === EXIT || (ranks[q] != null && ranks[q] < rank)));
  });
};

export const verifySafeCellCertificate = (net, opts, ranks) => checkSafeCellRanks(safeCellTurnTable(net, opts), ranks);

/** Least safe set under no-box re-routing. An all-ranked map rules out
 * structural traps for a fleet with the certified arrival menus. */
export const safeCells = (net, opts) => {
  const ranks = safeCellRanks(safeCellTurnTable(net, opts));
  const safe = Uint8Array.from(ranks, (rank) => Number(rank !== null));
  return { safe, ranks, count: safe.reduce((a, b) => a + b, 0), roadCells: net.roadCells };
};

/** R1. Fewest vehicles in a gridlock around a committed loop of physical length L (m), with jam
 * spacing sJam (m, front-to-front at standstill): ⌈L / sJam⌉. */
export const minGridlockVehicles = (loopMetres, sJam = 7.5) => Math.max(0, Math.ceil(loopMetres / sJam - 1e-9));

/** R1′. Where junction boxes are kept clear, a car at a stop line is held across the box, so a
 * loop of length L containing boxes of total length B needs at least ⌈(L − B) / sJam⌉ vehicles.
 * SUMO: the plain bound failed on 21/21 gridlock loops, this one held on 12/21 (short by ≤ 2.4). */
export const keptClearVehicles = (loopMetres, boxMetres, sJam = 7.5) => {
  if (!(loopMetres >= 0 && boxMetres >= 0)) throw new RangeError('keptClearVehicles: lengths must be non-negative');
  return minGridlockVehicles(Math.max(0, loopMetres - boxMetres), sJam);
};

/** R1 on a lane graph: girth in cells × cell length = the shortest committed loop in metres. */
export const jamGirthMetres = (girthCells, cellMetres) => girthCells * cellMetres;

/** R3. Earliest time a loop of length L (m) holding n0 vehicles can be in gridlock. Entries are
 * [{ s, lambda = 1, green = 0 }]: saturation flow s (veh/s), green fraction λ and green duration g (s).
 * Over any window of length t an entry is green at most λt + g, so its inflow is at most
 * min(s·t, s·(λt + g)). Gridlock needs L/sJam vehicles on the loop (R1), hence
 * t ≥ max(need / Σs, (need − Σ s·g) / Σ s·λ) with need = L/sJam − n0. */
export const closureTimeBound = ({ loopMetres, n0, entries, sJam = 7.5 }) => {
  const need = loopMetres / sJam - n0;
  if (need <= 0) return 0;
  const sum = (f) => entries.reduce((a, e) => a + f({ lambda: 1, green: 0, ...e }), 0);
  const pointwise = need / sum((e) => e.s);
  const phased = (need - sum((e) => e.s * e.green)) / sum((e) => e.s * e.lambda);
  return Math.max(pointwise, phased, 0);
};

/** R5. Upper envelope of the network flow (trips completed per unit time) at mean accumulation N:
 * min(N · vFree / meanTrip, cutCapacity). */
export const mfdEnvelope = ({ accumulation, vFree, meanTrip, cutCapacity }) =>
  Math.min((accumulation * vFree) / meanTrip, cutCapacity);

/** R1–R4 for one map and law, without simulation. Physical units: cells of cellMetres, jam spacing
 * sJam, and for R3 every entry to the loop discharging satFlow veh/s with greens of half a
 * cycleSeconds cycle (the simulator's two-phase signals). R2 (safe cells) needs CLASSIC and no box
 * rule, and is null otherwise; its rank certificate is re-checked. R1/R3 are null on an acyclic map. */
export const realBounds = (net, opts, { cellMetres = 7.5, sJam = 7.5, satFlow = 0.5, cycleSeconds = 90 } = {}) => {
  const rules = { ...DEFAULTS, ...opts };
  const J = jamGraph(net, rules);
  const loop = shortestCycle(J).map((u) => J.head[u]);
  const R2 = rules.box || rules.rule !== CLASSIC ? null : (() => {
    const table = safeCellTurnTable(net, rules);
    const ranks = safeCellRanks(table);
    return { safe: ranks.filter((r) => r !== null).length, roadCells: net.roadCells, verified: checkSafeCellRanks(table, ranks) };
  })();
  const R4 = { carsPerStep: throughputBound(net, rules.rule) };
  if (!loop.length) return { loop, R1: null, R2, R3: null, R4 };
  const on = new Set(loop);
  const loopMetres = loop.length * cellMetres;
  const boxMetres = loop.filter((c) => net.junction[c]).length * cellMetres;
  const entries = loop.filter((c) => net.inList.subarray(net.inStart[c], net.inStart[c + 1]).some((a) => !on.has(a))).length;
  const params = Array.from({ length: entries }, () => ({ s: satFlow, lambda: 0.5, green: cycleSeconds / 2 }));
  return {
    loop,
    R1: { cells: loop.length, loopMetres, boxMetres, vehicles: minGridlockVehicles(loopMetres, sJam), keptClear: rules.box ? keptClearVehicles(loopMetres, boxMetres, sJam) : null },
    R2,
    R3: { entries, params, seconds: closureTimeBound({ loopMetres, n0: 0, entries: params, sJam }) },
    R4,
  };
};
