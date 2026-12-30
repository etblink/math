"""Exact check of the uniform local operator (evidence C). Run: python3 triangle_gauge.py [> triangle_gauge.out]

Re-derives, from the literal gamma table and with formulas written for `lean/TriangleGauge.lean` (not the
Project Lead's code path for signs), that in the gauged basis every one of the 48 literal terms depends only on its own
triangle, that the two terms of an edge cancel on equal bits and add to the same real sign on unequal ones, and that
the 226 sectors of `compression.json` give back all 19,136 stored seed entries. Writes triangle_gauge.json."""
import sys,json
from itertools import combinations
from pathlib import Path
HERE=Path(__file__).resolve().parent; ROOT=HERE.parents[2]
LEAD=ROOT/'research/zero-modes-20261223/triangle-moments-20261230'
sys.path.insert(0,str(LEAD))
from moments import pinned,tables,decode
root=ROOT; gt=pinned(root,'gamma'); perm=tables(gt,'sourcePerm'); sign=tables(gt,'sourceSign'); seed=decode(pinned(root,'seed'))
C=json.loads((LEAD/'compression.json').read_text())
AX=((8,0),(7,1),(0,2))
V=[[None]*3 for _ in range(8)]; ph=[[0]*8 for _ in range(8)]
for f in C['local_phase_forms']:
    j,k=f['triangle'],f['occupation']; V[j]=f['vertices_by_opposite_axis']
    for x in range(3): ph[j][(1<<x) if k==1 else 7^(1<<x)]=(-f['gauge_i_powers'][x])%4
tri={V[j][x]:(j,x) for j in range(8) for x in range(3)}; assert len(tri)==24
order=[v for j in range(8) for v in sorted(V[j])]; pos={v:i for i,v in enumerate(order)}
inv=[(a,b) for a,b in combinations(range(24),2) if pos[a]>pos[b]]
def term(x,s):
    i,a=AX[x]; t=perm[i][s]; u=3*(s//2)+(a+1)%3; v=3*(t//2)+(a+2)%3
    return u,v,s%2,t%2,(0 if sign[i][s]==1 else 2)
def D(x,s,b):   # b list of 24 bits: Omega(b)+E(b)-Omega(b+du+dv) mod 4
    u,v,k,l,g=term(x,s)
    def Om(b): return 2*sum(b[p]*b[q] for p,q in inv)+sum(ph[j][sum(b[V[j][y]]<<y for y in range(3))] for j in range(8))
    low=lambda b,n:sum(b[:n])
    b1=b[:];b1[v]^=1;b2=b1[:];b2[u]^=1
    return (Om(b)+1+g+l+k+2*low(b,v+l)+2*low(b1,u+k)-Om(b2))%4
import random
random.seed(1)
S={}
for x in range(3):
    for s in range(16):
        u,v,*_=term(x,s); j,y=tri[u]; j2,z=tri[v]; assert j==j2 and {x,y,z}=={0,1,2}
        S.setdefault((x,j),[]).append(s)
        for t in range(8):
            loc=[0]*24
            for y in range(3): loc[V[j][y]]=t>>y&1
            d=D(x,s,loc)
            for _ in range(30):
                b=[random.randint(0,1) for _ in range(24)]
                for y in range(3): b[V[j][y]]=t>>y&1
                assert D(x,s,b)==d
assert all(len(v)==2 for v in S.values())
for (x,j),(s0,s1) in S.items():
    for t in range(8):
        loc=[0]*24
        for y in range(3): loc[V[j][y]]=t>>y&1
        y,z=[w for w in range(3) if w!=x]
        d0,d1=D(x,s0,loc),D(x,s1,loc)
        if (t>>y&1)==(t>>z&1): assert (d0-d1)%4==2
        else: assert d0==d1==(2 if t>>x&1 else 0)
# seed
tot={}
for m in C['sector_membership']:
    k=next(r for r in C['representatives'] if r['type']==m['type'] and r['id']==m['representative']); n=sum(m['type'])
    act=[m['active_order'][p] for p in m['factor_permutation']]; occ=m['occupations']; assert m['phase_i_power']==0
    es=[1 if occ[j]==1 else -1 for j in act]; ty=[-1]*m['type'][0]+[1]*m['type'][1]
    assert es==[m['overall_K_sign']*e for e in ty]
    for i,c in k['nonzero']:
        lab=[(i//3**(n-1-p))%3 for p in range(n)]
        z=[0 if o==0 else 7 for o in occ]
        for j,q in zip(act,lab): z[j]=(1<<q) if occ[j]==1 else 7^(1<<q)
        mask=sum(1<<V[j][y] for j in range(8) for y in range(3) if z[j]>>y&1)
        O=(2*sum((mask>>p&1)*(mask>>q&1) for p,q in inv)+sum(ph[j][z[j]] for j in range(8)))%4
        assert O%2==0 and mask not in tot
        tot[mask]=m['signed_scale']*c*(1 if O==0 else -1)
assert tot==seed
# gauge read as acting on coefficients instead of basis vectors: the exponents are wrong
bad=0
for x in range(3):
    for s_ in range(16):
        for t in range(8):
            loc=[0]*24; j=tri[term(x,s_)[0]][0]
            for y in range(3): loc[V[j][y]]=t>>y&1
            y,z=[w for w in range(3) if w!=x]
            if (t>>y&1)!=(t>>z&1):
                keep=[r[:] for r in ph]
                for r in ph: r[:]=[(-q)%4 for q in r]
                bad+=D(x,s_,loc) not in (0,2) or D(x,s_,loc)!=(2 if t>>x&1 else 0)
                for r,q in zip(ph,keep): r[:]=q
print('seed entries reproduced',len(tot),'; wrong exponents with the opposite gauge direction',bad)
json.dump(dict(vertices_by_opposite_axis=V,basis_phases=ph,inverted_pairs=len(inv),literal_spins={f'{x},{j}':v for (x,j),v in S.items()},seed_entries=len(tot),opposite_gauge_direction_failures=bad),open(HERE/'triangle_gauge.json','w'),indent=1)
