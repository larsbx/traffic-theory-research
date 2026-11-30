"""Exact certificate arithmetic and legacy replay. No simulator dependency.

A checked arithmetic certificate is conditional on external geometric and holding
premises. This module never labels legacy aggregate data as physical validation.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from fractions import Fraction as F
from pathlib import Path

BASE_REV = '8525744119e39f388692bdd2e139b1fd240e0a5f'
DATA_BLOB = 'd4d9400118ecfb30c031dc57388bfde950ae17b7'


def q(value):
    if isinstance(value, bool) or not isinstance(value, (int, str, F)):
        raise ValueError('exact integer or decimal/rational string required')
    return F(value)


def ceil(x):
    return -(-x.numerator // x.denominator)


def lower_count(L, S, A):
    L, S, A = map(q, (L, S, A))
    if min(L, A) < 0 or S <= 0:
        raise ValueError('invalid distance budget')
    return max(0, ceil((L - A) / S))


def natural(value):
    if type(value) is not int or value < 0:
        raise ValueError('nonnegative integer required')
    return value


def check_arithmetic(rows, L, S, A, k):
    """Mirrors Traffic.R1H.check, including refusal of malformed input."""
    L, S, A, k = map(natural, (L, S, A, k))
    if not isinstance(rows, list):
        raise ValueError('rows must be a list')
    data = []
    for r in rows:
        if not isinstance(r, list) or len(r) != 3:
            raise ValueError('row must be [headUpper, ordinaryUpper, extraUpper]')
        data.append(tuple(map(natural, r)))
    return (all(h <= s + a and s <= S for h, s, a in data)
            and L <= sum(h for h, s, a in data)
            and sum(a for h, s, a in data) <= A and S > 0
            and (k == 0 or (k - 1)*S + A < L))


def exact_integer_certificate(rows, L, S, A):
    """Scale rational distances to integers exactly; no rounding or float eps."""
    from math import lcm
    r = [[q(x) for x in row] for row in rows]
    L, S, A = map(q, (L, S, A))
    scale = lcm(*(x.denominator for row in r for x in row),
                L.denominator, S.denominator, A.denominator)
    k = lower_count(L, S, A)
    ints = [[int(x*scale) for x in row] for row in r]
    params = [int(x*scale) for x in (L, S, A)] + [k]
    return {'unitsPerMetre': scale, 'rows': ints, 'parameters': params,
            'accepted': check_arithmetic(ints, *params)}


def legacy_row(run, c, i):
    n = natural(c['n']); L, B, M, O = map(q, (c['length'], c['box'], c['maxHeadway'], c['maxOffBoxHeadway']))
    if n == 0 or not 0 <= B <= L or not 0 <= O <= M:
        raise ValueError('invalid legacy summary')
    nominal = F(15, 2)
    # Fixed before these data: old collector's raw-gap gates 3m / 30m.
    # Conditional on the original nominal 5m length / 2.5m minGap for ALL vehicles.
    detector_cap = F(75, 2)
    return dict(place=run['place'], period=run['period'], seed=run['seed'], reroute=run['reroute'], cycle=i,
                n=n, oldBound=lower_count(L, nominal, B), oldPass=L-B <= n*nominal,
                deficitMetres=str(L-B-n*nominal), maxOffBox=str(O), nominalLocalPass=O <= nominal,
                detectorConditionalBound=lower_count(L, detector_cap, 0),
                detectorAggregateCompatible=L <= n*detector_cap and M < detector_cap,
                physicalCertificate='unavailable: aggregate-only legacy record')


def load_legacy(path):
    raw = Path(path).read_bytes()
    blob = hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
    if blob != DATA_BLOB:
        raise ValueError(f'expected original Git blob {DATA_BLOB}; got {blob}')
    obj = json.loads(raw, parse_float=str)
    return [(r, c, i) for r in obj['results'] for i, c in enumerate(r['r1Cycles'])]


def main():
    p = argparse.ArgumentParser(); p.add_argument('path'); p.add_argument('--extract', action='store_true', help='use explicitly labelled transcribed fixture, not source-blob replay')
    a = p.parse_args()
    if a.extract:
        obj = json.loads(Path(a.path).read_text(), parse_float=str)
        rows = [(r, r, r['cycle']) for r in obj['cycles']]
    else:
        rows = load_legacy(a.path)
    out = [legacy_row(*r) for r in rows]
    print(json.dumps({'evidence': 'transcribed extract' if a.extract else 'verified Git blob', 'cycles': len(out),
                      'oldFailures': sum(not x['oldPass'] for x in out),
                      'localNominalFailures': sum(not x['nominalLocalPass'] for x in out),
                      'conditionalDetectorCompatible': sum(x['detectorAggregateCompatible'] for x in out),
                      'rows': out}, indent=2))

if __name__ == '__main__':
    main()
