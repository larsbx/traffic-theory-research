# Configurations modulo torus translation: exact counts

**Research note — 30 November 2026.** This carries out item 2 of the
[cross-repository bridges](2026-11-30-cross-repository-bridges.md): counting configurations
modulo the translation group ℤ_W × ℤ_H. It uses Burnside's lemma, the method of
`arborescent-tangle-research` (`flips.burnside_flip_counts`). It gives exact finite counts and
records observations. **No new theorem is claimed.**

## Method

Both update rules commute with every translation. For CLASSIC this is the kernel-checked
`TorusTranslation.lean`; `tests/test_symmetry.py` checks both rules. Hence the terminal class
(JAM / FREE / MIXED, `bml.exhaustive`) and the species counts (n_E, n_N) are translation
invariants. [`bml/symmetry.py`](../../bml/symmetry.py) counts orbits per (class, n_E, n_N)
in two independent ways:

1. **Direct:** count the states that are the least encoding among their W·H translates.
2. **Burnside:** orbits = (1/WH) Σ_g |Fix(g)|. For each translation g, the configurations it
   fixes are those constant on each cycle of g acting on cells. They are enumerated from that
   cycle decomposition, and each is classified by lookup.

The tests check that (1) = (2) for every key, on every torus with W·H ≤ 12, under both rules.
They also check that the grand total equals the closed form

  Σ_{(a,b)} 3^{WH / lcm(W/gcd(a,W), H/gcd(b,H))} / WH,

which reduces to the 3-colour necklace numbers (OEIS A000031) on 1×n.

## Counts (CLASSIC unless stated)

| H×W | all | JAM | FREE | MIXED | n_F (Thm F) | FREE orbits at n_F | least jam n | jam orbits at least n | TRAIN JAM |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2×2 | 27 | 11 | 7 | 9 | 2 | 4 | 2 | 2 | 1 |
| 2×3 | 130 | 44 | 9 | 77 | 3 | 2 | 2 | 1 | 9 |
| 3×2 | 130 | 44 | 9 | 77 | 3 | 2 | 2 | 1 | 9 |
| 3×3 | 2211 | 675 | 232 | 1304 | 6 | 14 | 3 | 2 | 338 |
| 2×4 | 855 | 238 | 33 | 584 | 4 | 11 | 2 | 1 | 64 |
| 4×2 | 855 | 238 | 33 | 584 | 4 | 11 | 2 | 1 | 64 |
| 2×5 | 5934 | 1372 | 53 | 4509 | 5 | 4 | 2 | 1 | 500 |
| 3×4 | 44368 | 14011 | 139 | 30218 | 6 | 20 | 3 | 1 | 8599 |
| 4×3 | 44368 | 14157 | 139 | 30072 | 6 | 20 | 3 | 1 | 8598 |
| 2×6 | 44487 | 8761 | 225 | 35501 | 6 | 46 | 2 | 1 | 3289 |
| 6×2 | 44487 | 8761 | 225 | 35501 | 6 | 46 | 2 | 1 | 3289 |

Columns:
- **n_F** is the Theorem F free-flow capacity (`extremal.max_free`); no free-flow orbit has
  more cars, as the test checks.
- **least jam n** is the smallest car count of a JAM configuration.
- **TRAIN JAM** counts the JAM orbits under the TRAIN rule.

## Observations (finite, not proved here)

1. **Minimal jams are unique up to translation.** On every size above, the least jammed
   population is min(W, H). It is realised by exactly one orbit when W ≠ H, and by two when
   W = H. Every such configuration was checked to be a single full lane: an east row
   (W cars) or a north column (H cars). So the orbits are the shorter-side lane, and both
   orientations on a square.
   A proof would sharpen G1 (gridlock exists ⟺ min(W,H) ≤ n ≤ WH) at its lower boundary.
2. **Transposition is not a symmetry.** On 3×4 and 4×3 the JAM counts differ (14011 vs 14157),
   and so do the MIXED counts. The map that transposes the torus and swaps the species turns
   "east, then north" into "north, then east", which is a different dynamics. The 2×W and W×2
   tables agree on these sizes.
3. **Free flow is transposition-symmetric on these sizes.** The FREE counts agree on 3×4 and
   4×3 (139), consistent with Lemma R. Its static conditions C1–C3 are symmetric under that
   map.

## Reproduce

```sh
python -m pytest -q tests/test_symmetry.py
```
