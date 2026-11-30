"""Advisory R1H guard. No signal actuation, no physical safety claim."""
from dataclasses import dataclass
from typing import Mapping


@dataclass(frozen=True)
class Cycle:
    name: str
    lanes: tuple[str, ...]
    length_lower: int
    ordinary_upper: int
    extra_upper: int


def nat(x):
    if type(x) is not int or x < 0:
        raise ValueError('expected nonnegative integer')
    return x


def advise(cycles, occupancy_upper: Mapping, additions_upper: Mapping):
    """One common integer length unit. Inputs are external, independent bounds.

    All possible affected cycles must be supplied for network-wide inference.
    Each cycle lane set must cover all possible member vehicles. No departures
    credited. Additions include ALL simultaneous entries/moves, conservatively.
    Unknown or invalid data raises; caller must treat refusal as no certificate.
    """
    cycles = tuple(cycles)
    if not cycles or len({c.name for c in cycles}) != len(cycles):
        raise ValueError('missing or duplicate cycles')
    if set(occupancy_upper) != set(additions_upper) or not occupancy_upper:
        raise ValueError('explicit bound required for every monitored lane')
    projected = {lane: nat(n) + nat(additions_upper[lane])
                 for lane, n in occupancy_upper.items()}
    rows = []
    for c in cycles:
        if not c.name or not c.lanes or len(set(c.lanes)) != len(c.lanes):
            raise ValueError('invalid cycle identity or lane set')
        if not set(c.lanes) <= projected.keys():
            raise ValueError('missing monitored lane')
        L, S, A = map(nat, (c.length_lower, c.ordinary_upper, c.extra_upper))
        if L == 0 or S == 0:
            raise ValueError('positive length and ordinary cap required')
        n = sum(projected[lane] for lane in c.lanes)
        k = max(0, (L - A + S - 1) // S)
        margin = k - n
        excluded = n * S + A < L
        rows.append(dict(cycle=c.name, projected_upper=n, necessary_count=k,
                         margin=margin, excluded=excluded))
    return dict(status=('conditional-exclusion' if all(r['excluded'] for r in rows)
                        else 'exclusion-not-established'), cycles=rows,
                scope='supplied-cycles-only', actuation=False)


if __name__ == '__main__':
    import unittest
    from itertools import product

    class Controls(unittest.TestCase):
        def test_batch(self):
            c = Cycle('loop', ('a', 'b'), 600, 21, 108)  # half-metre ticks
            self.assertEqual(advise([c], {'a': 10, 'b': 10}, {'a': 3, 'b': 0})['status'],
                             'conditional-exclusion')
            self.assertEqual(advise([c], {'a': 10, 'b': 10}, {'a': 3, 'b': 1})['status'],
                             'exclusion-not-established')

        def test_overlap(self):
            cs = [Cycle('x', ('a', 'b'), 5, 2, 0), Cycle('y', ('b', 'c'), 4, 2, 0)]
            r = advise(cs, {'a': 0, 'b': 1, 'c': 0}, {'a': 0, 'b': 1, 'c': 0})
            self.assertEqual([x['excluded'] for x in r['cycles']], [True, False])
            self.assertFalse(r['actuation'])

        def test_refusal(self):
            c = Cycle('x', ('a',), 5, 2, 0)
            for cs, occ, add in [([], {'a': 0}, {'a': 0}),
                                 ([c, c], {'a': 0}, {'a': 0}),
                                 ([c], {'a': 0}, {}),
                                 ([c], {'b': 0}, {'b': 0}),
                                 ([c], {'a': 0}, {'a': -1}),
                                 ([c], {'a': True}, {'a': 0}),
                                 ([Cycle('x', ('a', 'a'), 5, 2, 0)], {'a': 0}, {'a': 0})]:
                with self.assertRaises(ValueError):
                    advise(cs, occ, add)

        def test_exhaustive(self):
            count = 0
            for L, S, A, n, a in product(range(1, 11), range(1, 5), range(6), range(6), range(4)):
                r = advise([Cycle('x', ('a',), L, S, A)], {'a': n}, {'a': a})['cycles'][0]
                self.assertEqual(r['excluded'], n + a < r['necessary_count'])
                if r['excluded']:
                    self.assertFalse(any(L <= m*S+A for m in range(n+a+1)))
                count += 1
            self.assertEqual(count, 5760)

    unittest.main()
