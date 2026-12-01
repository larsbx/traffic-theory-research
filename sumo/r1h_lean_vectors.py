"""Emit Lean closed decisions from Python certificate vectors; run in pinned Lean.
No claim of correspondence until the generated Lean module passes kernel replay.
"""
import itertools
from r1h import check_arithmetic

print('import Traffic.R1H\nopen Traffic.R1H\nset_option maxRecDepth 4096')
rows=[[],[[10,7,3]],[[11,7,3]],[[10,7,3],[12,8,4]],[[100,75,25]]*10]
for rs in rows:
    for S,A,k in itertools.product([0,7,8,75],[0,3,7,100,250],[0,1,2,3,10,12]):
        L=sum(r[0] for r in rs)
        want=check_arithmetic(rs,L,S,A,k)
        data='['+', '.join('⟨'+', '.join(map(str,r))+'⟩' for r in rs)+']'
        print(f'example : check {data} {L} {S} {A} {k} = {str(want).lower()} := by decide')
