import hashlib
import itertools
import json
import pathlib
import unittest
from r1h import check_arithmetic, exact_integer_certificate, legacy_row, lower_count, load_legacy
from r1h_capture import reconcile, conditional_certificate

NET = b'''<net><edge id="a"><lane id="a_0" index="0" length="10"/></edge>
<edge id="b"><lane id="b_0" index="0" length="10"/></edge>
<edge id=":j" function="internal"><lane id=":j_0" index="0" length="2"/></edge>
<connection from="a" to="b" fromLane="0" toLane="0" via=":j_0"/>
<connection from=":j" to="b" fromLane="0" toLane="0"/>
<connection from="b" to="a" fromLane="0" toLane="0"/></net>'''
SHA = hashlib.sha256(NET).hexdigest()

def obs():
    return {'schema':'r1h-observation-v1','rows':[
        {'type':'car','id':'a','leader':'b','lane':'a_0','pos':'9','laneLength':'10','speed':'0','wait':'120',
         'length':'5','minGap':'2.5','gap':'4.5','nextLinks':[['b_0',True,True,False,':j_0','G','s',2]]},
        {'type':'car','id':'b','leader':'a','lane':'b_0','pos':'9','laneLength':'10','speed':'0','wait':'120',
         'length':'5','minGap':'2.5','gap':'2.5','nextLinks':[['a_0',True,True,False,'','G','s',0]]}]}

class TestR1H(unittest.TestCase):
    def test_direction(self):
        self.assertEqual(lower_count(100,'7.5',25),10)
        self.assertEqual(lower_count(100,'7.5',10),12)
        self.assertTrue(check_arithmetic([[100,75,25]]*10,1000,75,250,10))
        self.assertFalse(check_arithmetic([[100,75,25]]*10,1000,75,100,12))
    def test_exact(self):
        c=exact_integer_certificate([['0.3','0.2','0.1'],['0.7','0.4','0.3']], '1','0.4','0.4')
        self.assertTrue(c['accepted']); self.assertEqual(c['parameters'][-1],2)
    def test_malformed(self):
        for bad in [-1,True,1.1,'2']:
            with self.assertRaises(ValueError): check_arithmetic([[bad,1,0]],1,1,0,1)
        with self.assertRaises(ValueError): lower_count(1,0,0)
    def test_exhaustive(self):
        count=accepted=0
        rows=list(itertools.product(range(3), repeat=3))
        for x,y in itertools.product(rows,repeat=2):
            for S,A,k in itertools.product(range(1,3),range(5),range(4)):
                L=x[0]+y[0]
                ok=check_arithmetic([list(x),list(y)],L,S,A,k)
                count+=1
                if ok:
                    accepted+=1
                    self.assertLessEqual(k,2)
                    self.assertLessEqual(L,2*S+A)
        print(f'bounded arithmetic vectors: {count}; accepted: {accepted}')
    def test_legacy(self):
        data=pathlib.Path(__file__).resolve().parents[1]/'docs/research/data/2026-11-24-sumo.json'
        rows=[legacy_row(*r) for r in load_legacy(data)]
        self.assertEqual(len(rows),20)
        self.assertEqual([(r['place'],r['seed'],r['reroute'],r['oldBound']) for r in rows if not r['oldPass']],
                         [('midtown',1,False,95),('midtown',2,True,95),('midtown',3,False,95),('bank',2,True,55)])
        self.assertTrue(all(not r['nominalLocalPass'] for r in rows))
        self.assertTrue(all(r['detectorAggregateCompatible'] for r in rows))
    def test_geometry(self):
        out=reconcile(obs(),NET,expected_net_sha256=SHA,tolerance='0')
        self.assertEqual(out['loopLength'],'22')
        self.assertEqual([e['internalDistance'] for e in out['edges']],['2','0'])
    def test_policy_independent(self):
        policy={'schema':'r1h-policy-v1','toleranceMetres':'0','ordinaryCap':'10',
                'totalExtraCap':'2','ordinaryByTypePair':{'car':{'car':'10'}},
                'extraClearance':{'cross':'0','same':'0'},'allowInternalDistance':True}
        raw=json.dumps(policy).encode(); ph=hashlib.sha256(raw).hexdigest()
        c=conditional_certificate(obs(),NET,raw,expected_net_sha256=SHA,expected_policy_sha256=ph)
        self.assertTrue(c['certificate']['accepted'])
        self.assertEqual(c['certificate']['parameters'][-1],2)
        policy['totalExtraCap']='1'; changed=json.dumps(policy).encode()
        with self.assertRaises(ValueError): conditional_certificate(obs(),NET,changed,expected_net_sha256=SHA,expected_policy_sha256=ph)
        c=conditional_certificate(obs(),NET,changed,expected_net_sha256=SHA,expected_policy_sha256=hashlib.sha256(changed).hexdigest())
        self.assertFalse(c['certificate']['accepted'])
    def test_geometry_adversarial(self):
        for mutate in [lambda o:o['rows'][0].update(gap='4.6'),lambda o:o['rows'][0].update(leader='a'),
                       lambda o:o['rows'][0].update(wait='119'),lambda o:o['rows'][0].update(pos='11'),
                       lambda o:o['rows'][0]['nextLinks'][0].__setitem__(4,'wrong'),
                       lambda o:o['rows'][0]['nextLinks'][0].__setitem__(4,False),
                       lambda o:o['rows'][1].update(id='a')]:
            o=obs();mutate(o)
            with self.assertRaises(ValueError): reconcile(o,NET,expected_net_sha256=SHA,tolerance='0')
        with self.assertRaises(ValueError): reconcile(obs(),NET,expected_net_sha256='0'*64,tolerance='0')

if __name__=='__main__': unittest.main()
