// The app's real-traffic panel (realflow.realBounds) and the re-routing-aware FROZEN readout.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { rasterize, torus } from '../src/raster.js';
import { PLACES, WINDOW } from '../src/presets.js';
import { init, halfStep, fromGrid, LAWS, DEFAULTS, CLASSIC, TRAIN } from '../src/sim.js';
import { snapshot, frozenCars } from '../src/analysis.js';
import { jamGraph, girthOf, shortestCycle, throughputBound } from '../src/structure.js';
import { realBounds, keptClearVehicles, minGridlockVehicles, closureTimeBound, trapSet, safeCells } from '../src/realflow.js';

const presets = JSON.parse(readFileSync(new URL('../data/presets.json', import.meta.url)));
const nets = presets.places.map((p) => [p.id, rasterize(p.roads, { ...WINDOW, drive: PLACES.find((q) => q.id === p.id).drive })]);
const law = (name, extra = {}) => { const l = LAWS.find((x) => x.name === name); return { ...DEFAULTS, green: l.green, box: l.box, crossTurns: l.crossTurns, ...extra }; };

test('shortestCycle: a closed walk of the girth length along arcs of the graph, with distinct states', () => {
  for (const [id, net] of nets)
    for (const l of LAWS) {
      const J = jamGraph(net, law(l.name));
      const cyc = shortestCycle(J);
      assert.equal(cyc.length || Infinity, girthOf(J), `${id} ${l.name}`);
      assert.equal(new Set(cyc).size, cyc.length);
      cyc.forEach((u, i) => assert.ok(J.succ[u].some(([v]) => v === cyc[(i + 1) % cyc.length]), `${id} ${l.name}: arc ${i}`));
    }
  assert.equal(shortestCycle(jamGraph(torus(7, 5), DEFAULTS)).length, 5);
});

test("R1': kept-clear boxes lower the bound by the box length, never below zero", () => {
  assert.equal(keptClearVehicles(354, 0), minGridlockVehicles(354));
  assert.equal(keptClearVehicles(354, 76.6), Math.ceil((354 - 76.6) / 7.5));
  assert.equal(keptClearVehicles(30, 45), 0);
  assert.throws(() => keptClearVehicles(-1, 0));
});

test('realBounds: consistent with the primitives on every preset and law', () => {
  for (const [id, net] of nets)
    for (const l of LAWS) {
      const o = law(l.name);
      const b = realBounds(net, o);
      const g = girthOf(jamGraph(net, o));
      if (!Number.isFinite(g)) { assert.equal(b.R1, null, `${id} ${l.name}`); continue; }
      assert.equal(b.R1.loopMetres, g * 7.5);
      assert.equal(b.R1.vehicles, minGridlockVehicles(g * 7.5));
      assert.ok(b.R1.boxMetres >= 0 && b.R1.boxMetres <= b.R1.loopMetres);
      assert.equal(b.R1.keptClear, o.box ? keptClearVehicles(b.R1.loopMetres, b.R1.boxMetres) : null);
      assert.ok(b.R3.seconds > 0 && b.R3.entries >= 0);
      assert.equal(b.R3.seconds, closureTimeBound({ loopMetres: b.R1.loopMetres, n0: 0, entries: b.R3.params }));
      assert.equal(b.R4.carsPerStep, throughputBound(net, o.rule));
      if (o.box) assert.equal(b.R2, null);
      else assert.deepEqual([b.R2.safe, b.R2.roadCells], [safeCells(net, o).count, net.roadCells]);
      assert.equal(b.R2?.verified ?? true, true);
    }
});

test('FROZEN with re-routing drivers is the R2 trap, not the commitment certificate', () => {
  const [, net] = nets.find(([id]) => id === 'etoile');
  const o = law('FREE TURNS', { reroute: true, slow: 0.1 });
  let s = init(net, Math.round(net.roadCells * 0.4), 2, o);
  for (let t = 0; t < 400; t++) s = halfStep(net, s, o);
  const m = snapshot(net, s, o, 0);
  const trap = trapSet(net, s, o, { reroute: true });
  m.cert.frozen.forEach((f, k) => assert.equal(f > 0, trap[k] === 1, `car ${k}`));
  m.cert.cores.flat().forEach((k) => assert.equal(trap[k], 1));
  assert.ok(m.cert.count < m.onStreet, 're-routing leaves some cars free');
});

test('TRAIN with re-routing: no trap theorem applies, so nothing is claimed frozen (a full ring rotates)', () => {
  const net = torus(4, 3);
  const grid = [[1, 1, 1, 1], [0, 0, 0, 0], [0, 0, 0, 0]]; // one full eastbound row
  const o = { ...DEFAULTS, rule: TRAIN, reroute: true };
  const s = fromGrid(net, grid);
  const f = frozenCars(net, s, o);
  assert.equal(f.count, 0);
  assert.equal(f.proved, false);
  const next = halfStep(net, halfStep(net, s, o), o);
  assert.equal(next.moved + halfStep(net, s, o).moved > 0, true, 'the ring moves');
  assert.equal(frozenCars(net, s, { ...o, rule: CLASSIC }).proved, true);
});
