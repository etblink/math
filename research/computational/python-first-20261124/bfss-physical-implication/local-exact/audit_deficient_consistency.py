"""Check exact consistency of underdetermined fits, without filling any free coefficients.
The input is canonical occupation receipts pinned by each fixture audit. This is a
necessary consistency check, not uniqueness, reconstruction, or holdout qualification.
"""
import json, sys
from fractions import Fraction as F
from collections import defaultdict
from functools import lru_cache
from reconstruct_full_sections import D, FIT, FAMILIES, load, basis, designrow, blob, canon, fmt, matmul

@lru_cache(None)
def left_null(tags,deg,tensor):
    terms=basis(deg,tensor)
    idx=[(t,k) for t in tags for k in (range(3) if tensor else [None])]
    A=[designrow(t,terms,k) for t,k in idx]
    m,n=len(A),len(terms)
    W=[r+[F(i==j) for j in range(m)] for i,r in enumerate(A)]
    rank=0
    for j in range(n):
        p=next((k for k in range(rank,m) if W[k][j]),None)
        if p is None: continue
        W[p],W[rank]=W[rank],W[p];v=W[rank][j]
        W[rank]=[x/v for x in W[rank]]
        for k in range(m):
            if k!=rank and W[k][j]:
                v=W[k][j];W[k]=[x-v*y for x,y in zip(W[k],W[rank])]
        rank+=1
    assert all(not any(w[:n]) for w in W[rank:])
    L=[w[n:] for w in W[rank:]]
    assert all(not any(sum(a*b for a,b in zip(l,c)) for c in zip(*A)) for l in L)
    return idx,rank,n,L

def audit(tags):
    assert tags==FIT[:len(tags)]
    data={t:load(t) for t in tags}
    sym,ordered=data[tags[0]][1:3];assert all(v[1:3]==(sym,ordered) for v in data.values())
    report={};controls={};errors=[]
    for family,(shift,parity,tensor) in FAMILIES.items():
        keys=ordered if family in ('beta','nu','t') else sym
        for i,(l,r) in enumerate(keys):
            d,e=int(l.split(',')[1]),int(r.split(',')[1]);deg=d+e+shift
            if (d+e)%2!=parity:continue
            idx,rank,n,L=left_null(tuple(tags),deg,tensor)
            if rank==n:continue
            key=f'{deg}:{"tensor" if tensor else "scalar"}'
            rec=report.setdefault(key,dict(rank=rank,columns=n,rows=len(idx),nullity=n-rank,left_nullity=len(L),sections=0,checks=0,vacuous_sections=0))
            rec['sections']+=1
            y=[data[t][0][family][i][k] if tensor else data[t][0][family][i] for t,k in idx]
            residual=matmul(L,y)
            if any(residual):errors.append(dict(family=family,pair=[l,r],residual=list(map(fmt,residual))))
            rec['checks']+=len(residual);rec['vacuous_sections']+=not L
            if L and key not in controls:
                j=next(j for j,x in enumerate(L[0]) if x)
                damaged=y.copy();damaged[j]+=1
                assert any(matmul(L,damaged));controls[key]={'perturbed_row':j,'detected':True}
    out=dict(scope='Necessary exact consistency of deficient designs; no free coefficients fixed or holdouts used',fit=tags,inputs={t:blob((D/f'full_audit_{t}.json').read_bytes()) for t in tags},designs=report,detecting_controls=controls,errors=errors)
    (D/f'deficient_consistency_{len(tags)}fit.json').write_bytes(canon(out));print(json.dumps(out,indent=2));assert not errors
if __name__=='__main__':audit(FIT[:int(sys.argv[1])])
