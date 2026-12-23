"""Exact Spin(9) multiplicities of the asymptotic channel spaces (Racah-Speiser, integers only, doubled weights).

A = (44+84) x [l even]            bosonic channels
B = 128 x [l odd]                 fermionic channels, ORBITAL label (Gemini's correction)
C = 128 x [l even]                fermionic part of 'S x [l even]' (statement of Claim B in cell-argument.md)
For fixed lambda only l <= lambda_1 + 2 can contribute, so each multiplicity below is a complete finite sum."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
Z=(0,0,0,0); e=lambda i,s:tuple(2*s if k==i else 0 for k in range(4))
V9=[e(i,s) for i in range(4) for s in(1,-1)]+[Z]; S16=[t for t in product((1,-1),repeat=4)]
add=lambda *v:tuple(map(sum,zip(*v)))
W44=Counter(add(a,b) for a,b in combinations_with_replacement(V9,2)); W44[Z]-=1
W84=Counter(add(*c) for c in combinations(V9,3))
W128=Counter(add(a,b) for a in V9 for b in S16); W128.subtract(Counter(S16))
assert [sum(w.values()) for w in(W44,W84,W128)]==[44,84,128]
rho=(7,5,3,1)
def tensor(W,l):
    out=Counter()
    for mu,m in W.items():
        v=[mu[0]+2*l+7,mu[1]+5,mu[2]+3,mu[3]+1]; s=1
        for i in range(4):
            if v[i]<0: v[i]=-v[i]; s=-s
        if 0 in v or len(set(v))<4: continue
        for i in range(4):
            for j in range(3-i):
                if v[j]<v[j+1]: v[j],v[j+1]=v[j+1],v[j]; s=-s
        out[tuple(a-b for a,b in zip(v,rho))]+=s*m
    return Counter({k:x for k,x in out.items() if x})
def dim(l):
    n=d=1; v=[a+b for a,b in zip(l,rho)]
    for i in range(4):
        n*=v[i]; d*=rho[i]
        for j in range(i+1,4): n*=v[i]**2-v[j]**2; d*=rho[i]**2-rho[j]**2
    assert n%d==0; return n//d
L=14; T={}
for name,W in(('44',W44),('84',W84),('128',W128)):
    for l in range(L+3):
        T[name,l]=t=tensor(W,l); assert min(t.values())>0
        assert sum(m*dim(k) for k,m in t.items())==sum(W.values())*dim((2*l,0,0,0))
def total(names,par):
    c=Counter()
    for n in names:
        for l in range(L+3):
            if l%2==par: c.update(T[n,l])
    return Counter({k:m for k,m in c.items() if k[0]<=2*L})
A=total(['44','84'],0); B=total(['128'],1); C=total(['128'],0); A1=total(['44','84'],1)
print('types compared up to lambda_1 =',L)
print('128 x [odd] == 128 x [even] as multisets of types:',B==C,len(B),'types')
print('(44+84) x [even] == (44+84) x [odd]:',A==A1,'(control: must be False)')
N=lambda k:(k[1]+k[2])/2
print('largest lambda2+lambda3 occurring:',max(map(N,A)),max(map(N,B)))
f=lambda k:'('+','.join(str(x//2) if x%2==0 else f'{x}/2' for x in k)+')'
def dom(par):
    for a in range(par,2*L+1,2):
        for b in range(par,a+1,2):
            for c in range(par,b+1,2):
                for d in range(par,c+1,2):
                    if b+c<6: yield(a,b,c,d)
miss=[k for k in dom(1) if k not in B]; print('half-integer types with N<=2 that do NOT occur:',list(map(f,miss)))
miss=[k for k in dom(0) if k not in A]
print('integer types with N<=2 that do NOT occur (lambda_1<=7):',[f(k) for k in miss if k[0]<=14])
fam=Counter((k[1]//2,k[2]//2,k[3]//2,(k[0]//2)%2) for k in miss); print('families (l2,l3,l4,parity of l1):count',dict(sorted(fam.items())))
occ=Counter((k[1]//2,k[2]//2,k[3]//2,(k[0]//2)%2) for k in dom(0) if k in A); print('occurring families:',dict(sorted(occ.items())))
