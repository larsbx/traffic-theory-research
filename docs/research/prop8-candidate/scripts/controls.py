"""Independent snapshot scan + synchronous propagation oracle; standard library only."""
from itertools import product
from math import comb
from fractions import Fraction
import random

E,N=1,2

def forward(i,L,sp):
    y,x=divmod(i,L)
    return y*L+(x+1)%L if sp==E else ((y+1)%L)*L+x

def phase(s,L,sp,train=False,oracle=False):
    if oracle:
        movers={i for i,c in enumerate(s) if c==sp and s[forward(i,L,sp)]==0}
        if train:
            for _ in range(L-1):
                movers |= {i for i,c in enumerate(s) if c==sp and forward(i,L,sp) in movers}
            for i,c in enumerate(s):
                if c==sp and all(s[(i//L)*L+j if sp==E else j*L+i%L]==sp for j in range(L)):
                    movers.add(i)
    else:
        movers=set()
        for i,c in enumerate(s):
            if c!=sp: continue
            j=forward(i,L,sp)
            if train:
                for _ in range(L-1):
                    if s[j]!=sp: break
                    j=forward(j,L,sp)
            if s[j]==0 or (train and j==i): movers.add(i)
    dest={forward(i,L,sp) for i in movers}
    assert len(dest)==len(movers)
    out=list(s)
    for i in movers: out[i]=0
    for i in dest:
        assert out[i]==0
        out[i]=sp
    return tuple(out),len(movers)

def step(s,L,train=False,oracle=False):
    u,e=phase(s,L,E,train,oracle); v,n=phase(u,L,N,train,oracle)
    return v,e+n

def profiles(s,L):
    return (tuple(sum(s[y*L+x]==E for x in range(L)) for y in range(L)),
            tuple(sum(s[y*L+x]==N for y in range(L)) for x in range(L)))

def transverse(s,L):
    return (tuple(x for x in range(L) if all(s[y*L+x]!=E for y in range(L))),
            tuple(y for y in range(L) if all(s[y*L+x]!=N for x in range(L))))

def orbit(s,L,train,maxsteps=300):
    start=s; prof=profiles(s,L); seen=set(); history=[]
    for t in range(maxsteps+1):
        if s in seen: return None
        seen.add(s)
        v,m=step(s,L,train)
        assert (v,m)==step(s,L,train,True)
        assert profiles(v,L)==prof
        history.append(m)
        if m==0: return (t,s,history) if any(start) else None
        s=v
    return None

def show(s,L): return '\n'.join(''.join('.EN'[c] for c in s[i:i+L]) for i in range(0,L*L,L))

def search(L,train):
    rng=random.Random(5600+10*L+train)
    for trial in range(100000):
        m=rng.randrange(2*L,min(L*L,4*L)+1)
        if m%2: continue
        s=[0]*(L*L)
        for i,j in enumerate(rng.sample(range(L*L),m)):
            s[j]=E if i<m//2 else N
        s=tuple(s)
        if not all(transverse(s,L)): continue
        result=orbit(s,L,train)
        if result and not any(transverse(result[1],L)):
            print(L,train,trial,m,transverse(s,L),result[0],result[2],sep=' | ')
            print(show(s,L));print('->');print(show(result[1],L));return s,result
    raise RuntimeError('no witness')

if __name__=='__main__':
    for L in (4,8):
        for train in (False,True): search(L,train)

# Positive, source-independent certificate: non-wrapping disjoint strips suffice.
def strip_safe(s,L,train,k):
    r,c=profiles(s,L)
    if max(r)>=k or (not train and max(c)==L): return False
    return any(not any(c[x:x+k]) for x in range(L-k+1))

def frozen_profile(r,c,k):
    """Staircase with one pivot row and column in each consecutive block."""
    L=len(r)
    if len(c)!=L or not 1<=k<=L or min(r+c)<0 or max(r)+max(c)+8*k>=L:
        raise ValueError('invalid caps')
    blocks=[range(i*k,(i+1)*k if i+1<L//k else L) for i in range(L//k)]
    def pivots(v):
        ans=[]
        for block in blocks:
            p=next((j for j in block if v[j]>=4*k),None)
            if p is None: raise ValueError('missing high-capacity pivot')
            ans.append(p)
        return ans
    xs,ys=pivots(c),pivots(r)
    f=[0]*L; g=[0]*L
    for i,(x,y) in enumerate(zip(xs,ys)):
        xp=xs[i-1] if i else xs[-1]-L
        yn=ys[i+1] if i+1<len(ys) else ys[0]+L
        assert 1<=x-xp<=4*k and 1<=yn-y<=4*k
        for j in range(y,yn): f[j%L]=x%L
        for j in range(xp,x): g[j%L]=y%L
    s=[0]*(L*L)
    for y in range(L):
        for a in range(1,r[y]+1):
            pos=y*L+(f[y]-a)%L
            assert s[pos]==0; s[pos]=E
    for x in range(L):
        for b in range(1,c[x]+1):
            pos=((g[x]-b)%L)*L+x
            assert s[pos]==0; s[pos]=N
    s=tuple(s)
    assert profiles(s,L)==(tuple(r),tuple(c))
    assert any(s) and max(r)<L and max(c)<L
    for train in (False,True):
        assert step(s,L,train)==(s,0)==step(s,L,train,True)
    return s

def iid_upper(L,k,p,train=False):
    q=p/2
    tail=sum(comb(L,i)*q**i*(1-q)**(L-i) for i in range(k,L+1))
    strip=(1-q)**(k*L)
    return min(Fraction(1),L*tail+(1-strip)**(L//k)+(0 if train else L*q**L))

def fixed_upper(L,k,mE,mN,train=False):
    def choose(n,k): return comb(n,k) if 0<=k<=n else 0
    A=L*L
    a=Fraction(choose(A-k*L,mN),choose(A,mN))
    tail=sum(Fraction(choose(L,i)*choose(A-L,mE-i),choose(A,mE)) for i in range(k,L+1))
    ring=Fraction(choose(A-L,mN-L),choose(A,mN))
    if not a: return Fraction(1)
    return min(Fraction(1),L*tail+1/(L//k*a)+(0 if train else L*ring))

def census():
    L=3; boards=list(product(range(3),repeat=L*L))
    total=0; accepted=[0,0]; jams=[{},{}]
    for train in (False,True):
        outcomes={}
        for s in boards:
            u=s; path=[]; seen=set(); jam=False
            while u not in outcomes and u not in seen:
                seen.add(u);path.append(u)
                v,m=step(u,L,train)
                assert (v,m)==step(u,L,train,True)
                assert profiles(v,L)==profiles(u,L)
                if m==0:
                    jam=any(u); break
                u=v
            else: jam=outcomes.get(u,False)
            for v in path: outcomes[v]=jam
            for k in range(1,L+1):
                if strip_safe(s,L,train,k):
                    accepted[train]+=1; assert not outcomes[s]
            if outcomes[s]:
                n=sum(c!=0 for c in s); key=(s.count(E),s.count(N))
                jams[train][key]=jams[train].get(key,0)+1
        for p in (Fraction(1,10),Fraction(1,4),Fraction(1,2),Fraction(3,4),Fraction(1)):
            exact=sum(v*(p/2)**(e+n)*(1-p)**(L*L-e-n) for (e,n),v in jams[train].items())
            for k in range(1,L+1): assert exact<=iid_upper(L,k,p,train); total+=1
        for e in range(L*L+1):
            for n in range(L*L-e+1):
                exact=Fraction(jams[train].get((e,n),0),comb(L*L,e)*comb(L*L-e,n))
                for k in range(1,L+1): assert exact<=fixed_upper(L,k,e,n,train); total+=1
        print('census',train,len(boards),'jammed basins',sum(outcomes.values()),'accepted strip predicates',accepted[train])
    print('exact iid/fixed bound comparisons',total)
    # Full monochromatic lane: no movement in CLASSIC, hidden movement in TRAIN.
    ring=(E,E,E,0,0,0,0,0,0)
    assert step(ring,3,False)==(ring,0) and step(ring,3,True)==(ring,3)
    rng=random.Random(5656)
    for i in range(256):
        k=rng.randrange(2,5); L=20*k+rng.randrange(k)
        r=[rng.randrange(4*k+3) for _ in range(L)]; c=[rng.randrange(4*k+3) for _ in range(L)]
        for v in (r,c):
            for j in range(L//k):
                start=j*k;end=(j+1)*k if j+1<L//k else L
                pivot=rng.randrange(start,end)
                v[pivot]=4*k
                if j==0: v[next(a for a in range(start,end) if a!=pivot)]=0
            assert any(x==0 for x in v)
        frozen_profile(r,c,k)
    print('256 staircase profile witnesses, both rules')
    try: frozen_profile([0]*40,[0]*40,2)
    except ValueError: pass
    else: raise AssertionError('missing pivot accepted')
    try: frozen_profile([40]*40,[40]*40,2)
    except ValueError: pass
    else: raise AssertionError('over-cap profile accepted')

def pinned_correspondence():
    import hashlib
    from pathlib import Path
    import numpy as np
    import model_ref
    data=Path(model_ref.__file__).read_bytes()
    assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()=='e16900701548271b433eb81c21d6f2821a04795d'
    L=3; boards=list(product(range(3),repeat=L*L))
    batch=np.array(boards,dtype=np.int8).reshape((-1,L,L))
    n=0
    for train in (False,True):
        rule='train' if train else 'classic'
        out,m=model_ref.step(batch,rule)
        for i,s in enumerate(boards):
            assert step(s,L,train)==(tuple(out[i].ravel()),int(m[i])); n+=1
        for L2 in (4,8):
            s,res=search(L2,train)
            for t in range(res[0]+1):
                out,m=model_ref.step(np.array(s,dtype=np.int8).reshape(L2,L2),rule)
                assert step(s,L2,train)==(tuple(out.ravel()),int(m)); n+=1
                s=tuple(out.ravel())
    print('source-pinned full-step comparisons',n)

if __name__=='__main__':
    census()
    pinned_correspondence()
