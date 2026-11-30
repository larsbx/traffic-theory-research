"""Exact counts of configurations modulo torus translation (ℤ_W × ℤ_H).

Both update rules commute with every translation (CLASSIC: ``TorusTranslation.lean``;
both rules: ``tests/test_symmetry.py``). So the class of a configuration (JAM / FREE / MIXED,
``bml.exhaustive``) and its species counts are translation invariants, and

    orbits(class, n_E, n_N) = number of translation orbits of such configurations

is well defined. It is computed two independent ways, which the tests compare:

* ``orbit_counts_direct``: each state's orbit representative is its least encoding over all
  W·H translations;
* ``orbit_counts_burnside``: Burnside's lemma, (1/WH) Σ_g |Fix(g)|. Here Fix(g) is
  enumerated from the cycle decomposition of the cells under g: a configuration is fixed by
  g iff it is constant on each cycle.

``total_orbits`` is the closed form Σ_g 3^{c(g)} / WH, with c(a, b) = WH / ord(a, b) and
ord(a, b) = lcm(W / gcd(a, W), H / gcd(b, H)).
"""
from __future__ import annotations

from collections import Counter
from itertools import product
from math import gcd, lcm

import numpy as np

from bml.exhaustive import CHUNK, Classification, decode, encode

Key = tuple[int, int, int]  # (class, n_east, n_north)


def _translations(h: int, w: int):
    return product(range(h), range(w))


def _keys(c: Classification, idx: np.ndarray) -> np.ndarray:
    return np.stack([c.cls[idx], c.n_east[idx], c.n_north[idx]], axis=1)


def _count(rows: np.ndarray, weight: np.ndarray | None = None) -> Counter:
    out: Counter = Counter()
    for row, k in zip(map(tuple, rows.tolist()),
                      weight.tolist() if weight is not None else [1] * len(rows)):
        out[row] += k
    return out


def orbit_counts_direct(c: Classification) -> dict[Key, int]:
    """Count states that are the least encoding in their translation orbit."""
    size, reps = 3 ** (c.h * c.w), []
    for lo in range(0, size, CHUNK):
        idx = np.arange(lo, min(lo + CHUNK, size), dtype=np.int64)
        s = decode(idx, c.h, c.w)
        least = np.min([encode(np.roll(s, (b, a), axis=(1, 2)))
                        for b, a in _translations(c.h, c.w)], axis=0)
        reps.append(idx[least == idx])
    return dict(_count(_keys(c, np.concatenate(reps))))


def fixed_states(h: int, w: int, b: int, a: int) -> np.ndarray:
    """Encodings of every configuration invariant under the shift by (a east, b north)."""
    label = -np.ones((h, w), np.int64)
    cycles = 0
    for y, x in _translations(h, w):
        if label[y, x] < 0:
            yy, xx = y, x
            while label[yy, xx] < 0:
                label[yy, xx] = cycles
                yy, xx = (yy + b) % h, (xx + a) % w
            cycles += 1
    choice = decode(np.arange(3 ** cycles, dtype=np.int64), 1, cycles)[:, 0, :]
    return encode(choice[:, label])


def orbit_counts_burnside(c: Classification) -> dict[Key, int]:
    """Burnside's lemma, per (class, n_E, n_N)."""
    total: Counter = Counter()
    for b, a in _translations(c.h, c.w):
        total.update(_count(_keys(c, fixed_states(c.h, c.w, b, a))))
    group = c.h * c.w
    if any(v % group for v in total.values()):
        raise AssertionError("Burnside sums must be divisible by the group order")
    return {k: v // group for k, v in total.items()}


def total_orbits(h: int, w: int) -> int:
    """Closed form for the number of all configurations modulo translation."""
    def cycles(b: int, a: int) -> int:
        return h * w // lcm(w // gcd(a, w), h // gcd(b, h))
    return sum(3 ** cycles(b, a) for b, a in _translations(h, w)) // (h * w)


def by_class(counts: dict[Key, int]) -> dict[int, int]:
    """Marginal orbit counts per class."""
    out: Counter = Counter()
    for (cls, _, _), v in counts.items():
        out[cls] += v
    return dict(out)
