#!/usr/bin/env python3
"""VIDEO-002 independent exact finite replay; standard library only."""
from itertools import combinations, permutations, product
from collections import Counter
from random import Random

# Transcribed from video at 09:30. Labels mapped to nonzero F2^3.
blocks = tuple(map(frozenset, ('ABD','BCE','ACF','AEG','BFG','CDG','DEF')))
points = 'ABCDEFG'
labels = dict(zip(points, (1,2,4,3,6,5,7)))
assert len(set(blocks)) == 7
pair_counts = Counter(tuple(sorted(p)) for b in blocks for p in combinations(b, 2))
assert len(pair_counts)==21 and set(pair_counts.values())=={1}
assert all(sum(p in b for b in blocks)==3 for p in points)
assert all(len(a&b)==1 for a,b in combinations(blocks,2))
assert all(labels[a]^labels[b]^labels[c]==0 for a,b,c in (tuple(b) for b in blocks))
print('Fano: 7 points, 7 lines, 21 incident pairs; 21/21 point pairs and 21/21 line pairs unique')
M=tuple(tuple(int(p in b) for b in blocks) for p in points)
assert all(sum(M[i][k]*M[j][k] for k in range(7)) == (3 if i==j else 1) for i in range(7) for j in range(7))
assert len(set(M))==7
print('Incidence matrix: 49/49 Gram entries, M M^T = 2I + J; distinct rows = 7')
autos=[]
for image in permutations(points):
    f=dict(zip(points,image))
    if {frozenset(f[p] for p in b) for b in blocks}==set(blocks): autos.append(f)
assert len(autos)==168
assert {f['A'] for f in autos}==set(points)
assert len({(f['A'],f['B']) for f in autos})==42
print('Automorphisms: 168; one point orbit; 42 ordered distinct point pairs in orbit; 7 distinct profiles')
# Four-point affine plane over F2: satisfies all three video incidence axioms too.
affine=list(map(frozenset,combinations(range(4),2)))
assert all(sum(set(p)<=b for b in affine)==1 for p in combinations(range(4),2))
assert all(len(a&b)<=1 for a,b in combinations(affine,2))
assert all(len(b)==2 for b in affine)
assert any(not a&b for a,b in combinations(affine,2))
print('Axiom nonuniqueness: 4-point affine plane has 6 lines, disjoint lines; Fano has 7 points, 7 lines')
# Twin quotient loses cardinality: distinct one/two point sources, same quotient.
P1=('x',); P2=('x','y'); L=(1,2)
profiles=lambda P: {tuple(L) for p in P}
assert profiles(P1)==profiles(P2) and len(P1)!=len(P2)
print('Twin quotient: same profile quotient, original incidence counts 2 versus 4')
# Cayley-Dickson doubling: parameter s = e_new^2, s=-1 ordinary, s=+1 split.
# (a,b)(c,d)=(ac+s*conj(d)b, da+b*conj(c)); conjugate (conj(a),-b).
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def scale(s,x):return tuple(s*a for a in x)
def conj(x):return (x[0],)+tuple(-a for a in x[1:])
def mul(x,y,params):
    if not params:return (x[0]*y[0],)
    n=len(x)//2;a,b=x[:n],x[n:];c,d=y[:n],y[n:];p=params[:-1];s=params[-1]
    return add(mul(a,c,p),scale(s,mul(conj(d),b,p)))+add(mul(d,a,p),mul(b,conj(c),p))
def basis(i,n=8):return tuple(int(i==j) for j in range(n))
def norm(x,p):
    z=mul(x,conj(x),p);assert not any(z[1:]);return z[0]
ordinary=(-1,-1,-1);split=(-1,-1,1)
for name,p in [('octonion',ordinary),('split',split)]:
    signs=[]
    for i,j in product(range(8),repeat=2):
        z=mul(basis(i),basis(j),p);assert sum(v!=0 for v in z)==1 and abs(z[i^j])==1; signs.append(z[i^j])
    diag=[norm(basis(i),p) for i in range(8)]
    assert diag==([1]*8 if p==ordinary else [1]*4+[-1]*4)
    rng=Random(20261204)
    for _ in range(256):
        x=tuple(rng.randint(-4,4) for _ in range(8));y=tuple(rng.randint(-4,4) for _ in range(8))
        assert norm(mul(x,y,p),p)==norm(x,p)*norm(y,p)
    print(f'{name}: 64/64 XOR support; norm signature ({diag.count(1)},{diag.count(-1)}); 256/256 exact norm tests')
x=add(basis(0),basis(4));y=add(basis(0),scale(-1,basis(4)))
assert mul(x,y,split)==(0,)*8 and mul(x,y,ordinary)==scale(2,basis(0))
print('Same Fano support, different algebras: split has nonzero zero divisors (1+e4)(1-e4)=0; ordinary product=2')
# One-edge weighted Laplacian: same support, spectrum {0,2k}; test eigenvectors exactly.
for k in (1,2,3):
    H=((k,-k),(-k,k));apply=lambda x:tuple(sum(a*b for a,b in zip(r,x)) for r in H)
    assert apply((1,1))==(0,0) and apply((1,-1))==(2*k,-2*k)
print('Same adjacency, spectra {0,2}, {0,4}, {0,6} for positive edge weights 1,2,3')
assert abs(1+1)**2==4 and abs(1-1)**2==0
print('Same two paths, different signed amplitude: intensity 4 versus 0 (unnormalized)')
print('ALL EXACT FINITE CHECKS PASSED; no universal physical or Lean qualification claimed.')
