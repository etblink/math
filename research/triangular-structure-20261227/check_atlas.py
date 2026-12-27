"""Replay the triangle comparisons. Python 3.10+, standard library only."""
from itertools import combinations, product
from collections import Counter
from math import comb, gcd
from functools import reduce
from operator import xor

V = "ABCD"
E = ["".join(e) for e in combinations(V, 2)]
def mask(w):
    return reduce(xor, [1 << E.index("".join(sorted(e)))
                        for e in zip(w, w[1:]+w[:1])], 0)
def dual(x, y): return (x & y).bit_count() % 2
def span(xs):
    S = {0}
    for x in xs: S |= {s ^ x for s in S}
    return S
def rank(xs): return len(span(xs)).bit_length()-1
Z = {s for s in range(64)
     if all(sum((s >> j) & 1 for j,e in enumerate(E) if v in e)%2 == 0 for v in V)}
basis = [mask(w) for w in ("ABD","ACD","BCD")]
labels = {i:reduce(xor,(b for j,b in enumerate(basis) if i >> j & 1),0) for i in range(8)}
assert set(labels.values())==Z and len(Z)==8 and labels[7]==mask("ABC")
def line(a,b): return tuple(sorted([a,b,a^b]))
L = {line(a,b) for a,b in combinations(range(1,8),2)}
assert len(L)==7 and all(sum({a,b}<=set(l) for l in L)==1 for a,b in combinations(range(1,8),2))
assert {i for i,k in labels.items() if k.bit_count()==4}=={3,5,6}
assert rank([labels[i] for i in [3,5,6]])==2
assert mask('ABC') ^ mask('ACD') == mask('ABCD')
S = Counter(tuple(dual(i,e) for i in basis) for e in range(64))
assert len(S)==8 and set(S.values())=={8}
assert {tuple(i for i in range(1,8) if not dual(e,labels[i])) for e in range(64)
        if any(dual(e,i) for i in basis)}==L
assert all(dual(63,c)==(c.bit_count()%2) for c in Z)
assert len({tuple(dual(e,labels[i]) for i in [3,5,6]) for e in range(64)})==4
assert len({tuple(dual(e,labels[i]) for i in [3,5,1]) for e in range(64)})==8
Q = [len(Z)//len(span((basis+[labels[7]])[:i]))-1 for i in range(5)]
assert Q==[7,3,1,0,0]
print("K4 cycle labels:", {i:[e for j,e in enumerate(E) if s>>j&1] for i,s in labels.items()})
print("Fano lines:",sorted(L),"nonzero H1 counts:",Q)
planes = set()
C = Counter()
for support in combinations(range(8),4):
    shifts = [sum(1 << (i^j) for i in support) for j in range(8)]
    r = rank(shifts)
    C[r]+=1
    assert r==(2 if reduce(xor,support)==0 else 4)
    if r==2: planes.add(support)
assert C=={2:14,4:56}
assert {a[1:] for a in planes if 0 in a}==L
assert {tuple(sorted(set(range(8))-set(a))) for a in planes if 0 not in a}=={(0,)+l for l in L}
assert all(sum(set(t)<=set(p) for p in planes)==1 for t in combinations(range(8),3))
print("AH4-C4 ranks:",C)
for n in range(19):
    counts = Counter(s.count("1") for s in map("".join,product("01",repeat=n)) if "11" not in s)
    assert counts=={k:comb(n+1-k,k) for k in range((n+1)//2+1)}
for m in range(1,9):
    N = 2**m-1
    pascal = {(r-k,k,N-r) for r in range(N+1) for k in range(r+1) if comb(r,k)%2}
    words = {(i,j,N-i-j) for i in range(N+1) for j in range(N-i+1)
             if (comb(N,i)*comb(N-i,j))%2}
    assert pascal==words and len(words)==3**m
print("Blink counts pass through n=18. At N=255,",len(words),"odd multinomial entries.")
# 800 times the published symbol matrices. Integer weights specify a belief up to scale.
T = [[[ (18 if i==j else 1)*(34 if j==a else 3) for j in range(3)]
       for i in range(3)] for a in range(3)]
assert T[0]==[[612,3,3],[34,54,3],[34,3,54]]
assert all(sum(sum(t[i]) for t in T)==800 for i in range(3))
def step(w,a):
    q = tuple(sum(w[i]*T[a][i][j] for i in range(3)) for j in range(3))
    return tuple(x//gcd(*q) for x in q)
def next_counts(w):
    return tuple(sum(w[i]*sum(t[i]) for i in range(3)) for t in T)
def all_beliefs(n):
    B=[(1,1,1)]
    for _ in range(n): B=[step(w,a) for w in B for a in range(3)]
    return B
assert step((1,1,1),0)==(34,3,3)
B=all_beliefs(9)
assert len(B)==len(set(B))==3**9 and all(min(b)>0 for b in B)
assert len({tuple(i//gcd(*next_counts(b)) for i in next_counts(b)) for b in B})==len(B)
print("Mess3 length 9:",len(B),"distinct beliefs, all share full support, all next laws distinct.")

# RI-WD-13. B,C,D are bits 1,2,4 and reading A is bit 8.
def powerset(seq):
    seq=list(seq)
    for k in range(len(seq)+1): yield from combinations(seq,k)
def spaces(seq): return {frozenset(span(t)) for t in powerset(seq)}
X=set(range(1,8))
Uset=[u for u in spaces(range(1,16)) if 8 not in u]
assert len(Uset)==51
Dset={frozenset(t^8 for t in u if t&8) for u in Uset}
assert Counter(map(len,Dset))=={0:1,1:7,2:21,4:7}
assert {tuple(sorted(d)) for d in Dset if len(d)==4}=={p for p in planes if 0 not in p}
def classify(M):
    spans=spaces(M)
    return len({tuple(bool(d&v) for v in spans) for d in Dset})
menu_counts=Counter((len(M),classify(M)) for M in powerset(X))
print("RI-WD-13 (menu size, profiles) -> number of menus:", sorted(menu_counts.items()))
assert [classify(M) for M in [(1,2,4),(1,2,4,3),range(1,7),X]]==[18,26,36,36]
assert all(classify(X-{x})==36 for x in X)
# Two arrangements of the same words. Last observation gets largest place.
words9 = list(product(range(3),repeat=9))
coords = {tuple(sum(1<<i for i,x in enumerate(w) if x==y) for y in range(3)) for w in words9}
assert len(coords)==3**9 and min(map(sum,coords))==max(map(sum,coords))==511
assert all((i&j)|(i&k)|(j&k)==0 for i,j,k in coords)
print("Word example AAB vs ABA")
for w in [(0,0,1),(0,1,0)]:
    b=reduce(step,w,(1,1,1)); print(w,b,[round(x/sum(b),5) for x in b])

# Separate check, using actual sets of worlds. No row-space test for disclosure.
worlds={frozenset(range(16))}
for row in range(1,16):
    cuts=[frozenset(w for w in range(16) if (row&w).bit_count()%2==ans) for ans in (0,1)]
    worlds |= {h&c for h in worlds for c in cuts if h&c}
opened=[h for h in worlds if len({w>>3 for w in h})==2]
assert len(worlds)==307 and len(opened)==205
def settled(h, observed):
    a={w for w in h if w<8}
    b={w for w in h if w>=8}
    return not any(all((q & (i^j)).bit_count()%2==0 for q in observed) for i in a for j in b)
grouped={obs:tuple(settled(h,obs) for h in opened) for obs in powerset(range(1,8))}
def direct(M): return len(set(zip(*(grouped[obs] for obs in powerset(sorted(M))))))
for M in powerset(range(1,8)):
    n=direct(M)
    assert n==classify(M)
    if len(M)==3: assert n==(7 if M in L else 18)
    if len(M)==4: assert n==(26 if any(set(l)<=set(M) for l in L) else 30)
print("All 128 menu counts independently matched using 205 initially open supports.")
# A third-order statistic for the cyclic CRYST example.
def autocount(s,*shifts): return sum(all((i+d)%12 in s for d in shifts) for i in s)
cr1,cr2={0,1,4,6},{0,1,3,7}
assert all(autocount(cr1,i)==autocount(cr2,i) for i in range(12))
assert (autocount(cr1,1,4),autocount(cr2,1,4))==(1,0)
print("Cyclic triple offsets (1,4) distinguish the two sets.")

assert (autocount(cr1,-1,-4),autocount(cr2,-1,-4))==(0,0)
# A connected nerve with ten triangular faces. Orient each edge low to high.
F="123 134 145 156 126 235 346 245 356 246".split()
E6=["".join(e) for e in combinations("123456",2)]
chords=E6[5:]  # tree rooted at 1
def boundary(t):
    i,j,k=t
    return [{i+j:1,j+k:1,i+k:-1}.get(e,0) for e in chords]
def det(a):
    if not a: return 1
    return sum((-1)**i*b*det([r[:i]+r[i+1:] for r in a[1:]]) for i,b in enumerate(a[0]) if b)
M=[boundary(f) for f in F]
assert abs(det(M))==2
h=[int(e in "24 25 35 36 46".split()) for e in chords]
def parity(v): return sum(a*b for a,b in zip(v,h))%2
assert all(parity(r)==0 for r in M) and parity(boundary("124"))==1
print("Ten filled faces pass, loop 124 fails. Integral determinant:",det(M))

