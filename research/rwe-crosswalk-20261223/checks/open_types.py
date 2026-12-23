"""Which Spin(9) types does the averaged sector bound confine?  (exact weight enumeration; tau is the elementary constant)
Bracket: n + 8 + 2 th (k-8) - (1-th)(32/3) tau > 0 for every (n,k) allowed by the slice types, some th in [0,1]."""
import itertools, numpy as np
TAU=1.0976
sp=np.array(list(itertools.product((1,-1),repeat=4)))           # doubled weights
plus=sp[(sp<0).sum(1)%2==0]; minus=sp[(sp<0).sum(1)%2==1]
modes=np.vstack([plus,-minus])                                   # massive quasi-particle weights
sec=[{(0,0,0,0)}]+[set() for _ in range(16)]
for m in modes:
    for k in range(16,0,-1): sec[k]|={tuple(np.add(w,m)) for w in sec[k-1]}
pairs=[p for p in sp if p[0]>0]                                   # residual 256: half sums
res={tuple(sum(e*p for e,p in zip(es,pairs))//2) for es in itertools.product((1,-1),repeat=8)}
tot=[]
for k in range(17):
    s=set()
    for r in res:
        for w in sec[k]: s.add(tuple(np.add(r,w)))
    tot.append(np.array(sorted(s)))
def nmin(l):                                                      # l = doubled (l2,l3,l4), first weight unrestricted
    nus=[(a,b,c,d) for a in range(l[0],l[0]+9,2) for b in range(l[1],l[0]+1,2) for c in range(l[2],l[1]+1,2) for d in range(-l[2],l[2]+1,2)]
    nus=np.array(nus); out=[]
    for k in range(17):
        d=np.abs(nus[:,None,:]-tot[k][None]).sum(2)
        d=d[d%2==0]; out.append(int(d.min())//2)
    return out
ths=np.linspace(0,1,201); K=np.arange(17)
conf=[];opn=[];chan=[]
for par in (0,1):
    for l in itertools.product(range(par,19,2),repeat=3):
        if not l[0]>=l[1]>=l[2]: continue
        n=np.array(nmin(l)); N=(l[0]+l[1])/2
        best=max((n+8+2*th*(K-8)-(1-th)*32/3*TAU).min() for th in ths); fro=int((n+K).min())
        assert fro>=N-2
        name=tuple(a/2 for a in l)
        (chan if fro==0 else conf if best>1e-9 else opn).append((name,N,fro))
print('zero channel (frozen minimum 0):',[c[0] for c in chan])
print('confined: least N =',min(c[1] for c in conf),'; all N>=8 confined:',all(c[1]<8 for c in opn))
print('confined with N<8:',[c[0] for c in conf if c[1]<8])
print('not decided:',len(opn)); print([c[0] for c in opn])
print('frozen minimum = max(N-2,0) for all tested:',all(f==max(np.ceil(N-2),0) for _,N,f in chan+conf+opn))
