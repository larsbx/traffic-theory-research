#!/usr/bin/env python3
"""Independent RB-F controls; no repository imports or formula-based pruning."""
from itertools import product
from math import gcd, lcm


def ceil(n, m): return (n + m - 1) // m


def frontier(w, h):
    g = gcd(w, h); m = w*h//g
    return {(e,n) for e in range(w*h+1) for n in range(w*h+1)
            if ceil(e,m)+ceil(n,m)<=g}


def independent(mask, d):
    return not (mask & ((mask << 1 | mask >> (d-1)) & ((1<<d)-1)))


def check_counting():
    arc_checks = packing_checks = 0
    for g in range(1,7):
        d=2*g; full=(1<<d)-1
        # Exact independence numbers for every subset, by subset recurrence.
        alpha=[0]*(1<<d)
        for mask in range(1,1<<d):
            k=(mask & -mask).bit_length()-1
            rest=mask ^ (1<<k)
            alpha[mask]=max(alpha[rest],1+alpha[rest & ~(1<<((k-1)%d)) & ~(1<<((k+1)%d))])
        for a in range(1<<d):
            forbidden=a | ((a>>1)|(a<<(d-1)))&full | ((a>>2)|(a<<(d-2)))&full
            allowed=full & ~forbidden
            b=allowed
            while True:
                assert alpha[a]+alpha[b]<=g, (g,a,b)
                packing_checks+=1
                if b==0: break
                b=(b-1)&allowed
        # Enumerate independent occupancy on longer cycles. Validate every
        # missing-residue cut, not only one convenient representative.
        for q in range(1, 1+min(3, 24//d)):
            p=d*q
            def walk(i, mask):
                nonlocal arc_checks
                if i==p:
                    if not independent(mask,p): return
                    support=0
                    for j in range(p):
                        if mask>>j&1: support |= 1<<(j%d)
                    assert mask.bit_count()<=q*alpha[support]
                    for u in range(d):
                        if support>>u&1: continue
                        blocks=[0]*q
                        for j in range(p):
                            if mask>>j&1:
                                r=(j-u)%p
                                blocks[r//d] |= 1<<(j%d)
                        assert all(independent(b,d) for b in blocks)
                        assert sum(b.bit_count() for b in blocks)==mask.bit_count()
                        arc_checks+=1
                    return
                walk(i+1,mask)
                if i==0 or not (mask>>(i-1)&1): walk(i+1,mask|1<<i)
            walk(0,0)
    print(f'cyclic cut checks: {arc_checks:,}; cross-support packing checks: {packing_checks:,}')


def witness_check(state,w,h):
    """Check the candidate's actual witness construction, separately from dynamics."""
    g=gcd(w,h); d=2*g; m=w*h//g; witnesses=[]; full_support=0
    for k in (0,1):
        cs=[c for c in state if c[0]==k]
        def phase(c):
            _,x,y,z=c
            return 2*x+2*y+(z==1 if k==0 else z==2)
        support={phase(c)%d for c in cs}
        if len(support)==d:
            full_support+=1
            I=[next(c for c in cs if phase(c)%d==2*i) for i in range(g)]
        else:
            u=next(i for i in range(d) if i not in support)
            period=2*(w if k==0 else h); q=period//d
            lanes=h if k==0 else w
            blocks=[[] for _ in range(lanes*q)]
            for c in cs:
                lane=c[2] if k==0 else c[1]
                r=(phase(c)+d-u)%period
                assert r%d!=0
                blocks[q*lane+r//d].append(c)
            I=max(blocks,key=len)
        residues=[phase(c)%d for c in I]
        assert len(set(residues))==len(I)
        assert independent(sum(1<<r for r in residues),d)
        assert len(cs)<=m*len(I)
        witnesses.append(residues)
    E,N=witnesses
    endpoints=[v for r in E for v in ((r-1)%d,r)] + [v for r in N for v in (r,(r+1)%d)]
    assert len(endpoints)==len(set(endpoints))<=d
    return full_support


def negative_controls():
    # The aligned, uncut residue projection can falsely treat wrap-adjacent
    # residues as independent. On an 8-cycle positions 0 and 3 are legal,
    # but their residues on the 4-cycle are adjacent.
    assert independent((1<<0)|(1<<3),8)
    assert not independent((1<<0)|(1<<3),4)
    # Reverse the direction of a cross exclusion: delta=+1 is allowed at
    # g=2, delta=-1 is forbidden, and delta=-2 is also forbidden.
    d=4; a=0
    assert (1-a)%d not in {0,d-1,d-2}
    assert (3-a)%d in {0,d-1,d-2} and (2-a)%d in {0,d-1,d-2}
    # Capacity alone misses the integer species rounding obstruction.
    assert 1+5<=2*4 and (1,5) not in frontier(2,4)
    assert (4,4) in frontier(2,4)
    assert (1,1) not in frontier(1,5)
    print('negative controls: seam, directional exclusions, separate ceilings, coprime mixing passed')


def check_board(w,h):
    # Physical cells (quadrant 0=E private, 1=shared, 2=N private).
    # Car identities are (species,x,y,quadrant). No phase-class formulas.
    cars=[(k,x,y,z) for x in range(w) for y in range(h)
          for k,z in ((0,0),(0,1),(1,1),(1,2))]
    def nxt(c):
        k,x,y,z=c
        if k==0: return (k,x,y,1) if z==0 else (k,(x+1)%w,y,0)
        return (k,x,y,2) if z==1 else (k,x,(y+1)%h,1)
    period=2*lcm(w,h)
    def free(state, priority):
        initial=tuple(state); state=initial
        if len({c[1:] for c in state})!=len(state): return False
        for _ in range(period):
            occupied={c[1:] for c in state}; wants={}
            for c in state:
                t=nxt(c)
                if t[1:] not in occupied: wants.setdefault(t[1:],[]).append(t)
            winners=[min(v,key=lambda t:t[0]!=priority) for v in wants.values()]
            if len(winners)!=len(state): return False
            state=tuple(winners)
        assert set(state)==set(initial)
        return True
    # Independent pair simulations; pair compatibility implies global free
    # flow because all failures involve an occupied target or a contested target.
    compatible=[0]*len(cars)
    for i,a in enumerate(cars):
        for j in range(i+1,len(cars)):
            b=cars[j]; e=free((a,b),0); n=free((a,b),1)
            assert e==n
            if e: compatible[i] |= 1<<j
    realised=set(); states=0; full_support=0
    def visit(mask, picked, e,n):
        nonlocal states,full_support
        realised.add((e,n)); states+=1
        assert free(picked,0) and free(picked,1)
        full_support+=witness_check(picked,w,h)
        while mask:
            bit=mask & -mask; mask-=bit; i=bit.bit_length()-1; c=cars[i]
            visit(mask & compatible[i],picked+[c],e+(c[0]==0),n+(c[0]==1))
    visit((1<<len(cars))-1,[],0,0)
    assert realised==frontier(w,h), (w,h,realised^frontier(w,h))
    # For tiny boards also enumerate ALL valid assignments, including blocked states.
    raw=0
    if w*h<=5:
        # retain quadrant coordinates (None entries must not be dropped)
        local=list(product((None,0),(None,0,1),(None,1)))
        xy=list(product(range(w),range(h))); actual=set(); nf=0
        for assignment in product(local,repeat=w*h):
            state=[(k,x,y,z) for (x,y),vals in zip(xy,assignment) for z,k in enumerate(vals) if k is not None]
            f=free(state,0); assert f==free(state,1)
            raw+=1
            if f:
                nf+=1; actual.add((sum(c[0]==0 for c in state),sum(c[0]==1 for c in state)))
        assert actual==realised and nf==states
    print(f'{w}x{h}: {states:,} free states; {len(realised)} pairs; {raw:,} full assignments; {full_support:,} full-support species witnesses')
    return states,raw


if __name__=='__main__':
    check_counting()
    negative_controls()
    boards=[(1,1),(1,2),(2,1),(1,3),(3,1),(1,4),(4,1),(1,5),(5,1),(2,2),(2,3),(3,2),(2,4),(4,2),(3,3)]
    sums=[check_board(*b) for b in boards]
    print(f'TOTAL: {len(boards)} boards, {sum(a for a,b in sums):,} free states, {sum(b for a,b in sums):,} full assignments')
