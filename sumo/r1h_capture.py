"""Raw same-snapshot cycle evidence; intentionally not a physical certification.

Call capture_cycle(traci, ordered_ids) while TraCI is paused at the sample time.
Retains next-link tuple, route, lane positions, and gap components; no old box
subtraction. Independent .net.xml geometry verification follows below.
"""
from fractions import Fraction as F
from collections import defaultdict
import hashlib
import xml.etree.ElementTree as ET


def capture_cycle(traci, ids):
    v = traci.vehicle
    ids = list(ids)
    if len(ids) < 2 or len(set(ids)) != len(ids):
        raise ValueError('not a distinct-vehicle cycle')
    rows = []
    for ego, leader in zip(ids, ids[1:]+ids[:1]):
        obs = v.getLeader(ego, 30.0)
        if not obs or obs[0] != leader:
            raise ValueError('not a leader-only cycle')
        lane = v.getLaneID(ego)
        nextlinks = v.getNextLinks(ego)
        if any(len(x) != 8 or not isinstance(x[0], str) or not isinstance(x[4], str) for x in nextlinks):
            raise ValueError('unsupported vehicle.getNextLinks tuple layout')
        rows.append(dict(id=ego, leader=leader, lane=lane,
                         pos=str(v.getLanePosition(ego)), speed=str(v.getSpeed(ego)),
                         wait=str(v.getWaitingTime(ego)), minGap=str(v.getMinGap(ego)),
                         length=str(v.getLength(ego)), type=v.getTypeID(ego),
                         gap=str(obs[1]), laneLength=str(traci.lane.getLength(lane)),
                         route=list(v.getRoute(ego)), routeIndex=v.getRouteIndex(ego),
                         nextLinks=[list(x) for x in nextlinks], tls=[list(x) for x in v.getNextTLS(ego)],
                         stopState=v.getStopState(ego)))
    return {'schema':'r1h-observation-v1', 'time':str(traci.simulation.getTime()), 'rows':rows}


def read_network(raw):
    """Use XML lane lengths/connectivity, not the measured leader gap."""
    root = ET.fromstring(raw)
    lengths, edge_lane, internal = {}, {}, set()
    for e in root.findall('edge'):
        for l in e.findall('lane'):
            lid = l.attrib['id']; lengths[lid] = F(l.attrib['length'])
            edge_lane[e.attrib['id'], l.attrib['index']] = lid
            if e.attrib.get('function') == 'internal': internal.add(lid)
    links = defaultdict(set)
    for c in root.findall('connection'):
        a = edge_lane.get((c.attrib['from'], c.attrib['fromLane']))
        b = edge_lane.get((c.attrib['to'], c.attrib['toLane']))
        via = c.attrib.get('via', '')
        if a and b:
            if via and via not in lengths: raise ValueError('unknown via lane')
            links[a].add((b, via))
    return lengths, links, internal


def reconcile(observation, raw_net, *, expected_net_sha256, tolerance):
    """Partial geometry checker: same lane or one upcoming external link.

    Tolerance is a caller-supplied precommitted measurement parameter; it never
    increases a holding cap. Unsupported multi-link/ambiguous paths refuse.
    Success only certifies candidate geometry, not causal holding or persistence.
    """
    if hashlib.sha256(raw_net).hexdigest() != expected_net_sha256:
        raise ValueError('network hash mismatch')
    eps = F(tolerance)
    if eps < 0: raise ValueError('negative tolerance')
    if observation['schema'] != 'r1h-observation-v1': raise ValueError('schema')
    rows = observation['rows']; ids = [r['id'] for r in rows]
    if len(ids) < 2 or len(set(ids)) != len(ids): raise ValueError('duplicate or short cycle')
    lengths, links, internal = read_network(raw_net)
    used = defaultdict(list); results = []
    for r, t in zip(rows, rows[1:]+rows[:1]):
        if r['leader'] != t['id']: raise ValueError('broken successor')
        if not (0 <= F(r['speed']) < F('0.1') and F(r['wait']) >= 120): raise ValueError('not stopped')
        a,b = r['lane'],t['lane']; p,z = F(r['pos']),F(t['pos'])
        if not (0 <= p <= lengths[a] and 0 <= z <= lengths[b]): raise ValueError('position outside lane')
        if abs(F(r['laneLength'])-lengths[a]) > eps: raise ValueError('lane length mismatch')
        if a == b and p < z:
            segments = [(a,p,z)]
        else:
            if a in internal or b in internal or a == b: raise ValueError('unsupported internal endpoint or wrap')
            upcoming = r['nextLinks']
            if not upcoming or len(upcoming[0]) != 8: raise ValueError('missing next link')
            target, via = upcoming[0][0], upcoming[0][4]
            if not isinstance(target,str) or not isinstance(via,str) or target != b or (b,via) not in links[a]:
                raise ValueError('next link does not match network/leader lane')
            segments = [(a,p,lengths[a])]; seen = {a}; cur = via or b
            while cur != b:
                if cur not in internal or cur in seen: raise ValueError('invalid internal chain')
                seen.add(cur); segments.append((cur,F(0),lengths[cur]))
                choices = {(dst,iv) for dst,iv in links[cur] if dst == b}
                if len(choices) != 1: raise ValueError('ambiguous or incomplete internal connection')
                dst,iv = next(iter(choices)); cur = iv or dst
            segments.append((b,F(0),z))
        geo = sum((hi-lo for _,lo,hi in segments), F(0))
        box = sum((hi-lo for lane,lo,hi in segments if lane in internal), F(0))
        gap, mg, length = F(r['gap']), F(r['minGap']), F(t['length'])
        if mg < 0 or length <= 0: raise ValueError('invalid vehicle dimensions')
        h = gap+mg+length
        if geo <= 0 or h <= 0 or abs(h-geo) > eps: raise ValueError('headway/path disagreement')
        # Check fixed detector gate, not causality. Negative raw gap can be valid.
        if not (gap < 3 or (lengths[a]-p < 3 and gap < 30)):
            raise ValueError('outside original detector gate')
        for lane,lo,hi in segments:
            if hi > lo:
                if any(max(lo,x)<min(hi,y) for x,y in used[lane]): raise ValueError('overlapping loop arc')
                used[lane].append((lo,hi))
        results.append({'id':r['id'], 'geometry':str(geo), 'measuredHeadway':str(h), 'internalDistance':str(box),
                        'segments':[(lane,str(lo),str(hi)) for lane,lo,hi in segments]})
    return {'status':'candidate-geometry-reconciled-not-causality', 'networkSha256':expected_net_sha256,
            'tolerance':str(eps), 'loopLength':str(sum((F(x['geometry']) for x in results),F(0))), 'edges':results}


def conditional_certificate(observation, raw_net, policy_raw, *, expected_net_sha256,
                            expected_policy_sha256):
    """Apply a separately supplied policy, never infer caps from observations.

    Expected hashes must be selected by the caller before the run. Hash equality
    does not establish that policy approval actually preceded the observation.
    The output proves conditional arithmetic, not physical causality.
    """
    import json
    from r1h import exact_integer_certificate, q
    if hashlib.sha256(policy_raw).hexdigest() != expected_policy_sha256:
        raise ValueError('policy hash mismatch')
    policy = json.loads(policy_raw)
    if policy['schema'] != 'r1h-policy-v1': raise ValueError('policy schema')
    eps = q(policy['toleranceMetres']); S = q(policy['ordinaryCap']); A = q(policy['totalExtraCap'])
    g = reconcile(observation,raw_net,expected_net_sha256=expected_net_sha256,tolerance=str(eps))
    raw = observation['rows']; rows = []
    for r,t,e in zip(raw,raw[1:]+raw[:1],g['edges']):
        s = q(policy['ordinaryByTypePair'][r['type']][t['type']])
        cross = r['lane'] != t['lane']
        # An internal length is allowed only when the contract explicitly budgets it.
        allowance = q(policy['extraClearance']['cross' if cross else 'same'])
        a = allowance + (q(e['internalDistance']) if cross and policy['allowInternalDistance'] is True else 0)
        if min(s,allowance) < 0: raise ValueError('negative policy budget')
        head = max(q(e['geometry']), q(e['measuredHeadway']) + eps)
        rows.append([head,s,a])
    c = exact_integer_certificate(rows, q(g['loopLength']), S, A)
    return {'status':'conditional-arithmetic-accepted' if c['accepted'] else 'policy-refused',
            'networkSha256':expected_net_sha256,'policySha256':expected_policy_sha256,
            'geometry':g, 'certificate':c}
