"""Exact search for diagonal-field word reductions of literal cubic coefficients."""
import argparse,json,sys
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from math import lcm
import numpy as np
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--root',type=Path,default=Path('.'));ap.add_argument('--phi-coefficients',type=Path,required=True);ap.add_argument('--h3-coefficients',type=Path,required=True);args=ap.parse_args()
    sys.path.insert(0,str(args.root/'research/zero-modes-20261223/triangle-moments-20261230'))
    import moments as m
    p=m.tables(m.pinned(args.root,'gamma'),'sourcePerm');s=m.tables(m.pinned(args.root,'gamma'),'sourceSign');seed=m.decode(m.pinned(args.root,'seed'))
    e,g=m.make_graph(p,s); masks,_,_=m.active_masks(seed,g);ops=m.build_ops(masks,e)
    v=np.zeros(len(masks),dtype=np.int64);v[np.searchsorted(masks,list(seed))]=list(seed.values())
    words={():np.stack([v,np.zeros_like(v)])}
    for degree in range(1,4):
        for w in product(range(3),repeat=degree):
            words[w]=np.stack(m.step(*words[w[1:]],tuple(int(i==w[0]) for i in range(3)),ops))
    def solve(A,b):
        # Exact rational pivot selection on coordinate equations; only a few
        # independent rows are needed. Check resulting combination everywhere.
        n=A.shape[1]
        rows=[];piv=[]
        todo=np.flatnonzero(np.any(A!=0,axis=1)|(b!=0))
        for i in todo:
            r=[F(int(t)) for t in A[i]]+[F(int(b[i]))]
            for j,q in zip(piv,rows):
                f=r[j];r=[x-f*y for x,y in zip(r,q)]
            j=next((j for j in range(n) if r[j]),None)
            if j is None:
                if r[-1]:return None,len(rows)
                continue
            t=r[j];r=[x/t for x in r]
            rows.append(r);piv.append(j)
            # Stop once enough equations found; verify all coordinates below.
            if len(rows)==n:break
        sol=[F(0)]*n
        for j,r in reversed(list(zip(piv,rows))):
            sol[j]=r[-1]-sum(t*s for t,s in zip(r[:-1],sol))
        D=lcm(*(x.denominator for x in sol));q=[int(x*D) for x in sol]
        assert D*int(abs(b).max())+sum(abs(k)*int(abs(A[:,j]).max()) for j,k in enumerate(q))<2**63
        if not np.array_equal(A@np.array(q,dtype=np.int64),D*b):return None,len(rows)
        return sol,len(rows)
    out={}
    for fam,file in [('Phi',args.phi_coefficients),('H3x4',args.h3_coefficients)]:
        coeff=np.load(file);out[fam]={}
        for mon in sorted(coeff.files):
            v=coeff[mon];idx=np.searchsorted(masks,v[0]);assert np.array_equal(masks[idx],v[0])
            b=np.zeros((2,len(masks)),dtype=np.int64);b[:,idx]=v[1:]
            # All odd words of degree <=3 with the same coordinate sign parity.
            keys=[w for w in words if len(w)%2 and all(w.count(i)%2==int(mon[i])%2 for i in range(3))]
            A=np.stack([words[w].ravel() for w in keys],axis=1)
            sol,rank=solve(A,b.ravel())
            out[fam][mon]={'candidate_count':len(keys),'rank_at_stop':rank,'solution':None if sol is None else {''.join(map(str,k)):str(c) for k,c in zip(keys,sol) if c}}
            print(fam,mon,out[fam][mon],file=sys.stderr)
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
