"""Fits the core tables of `τ` and `β` with the Project Lead's evaluator `angular_blocks.py` (ten fit points, one further point as a test).

    python3 fit_core_tables.py OUT.json      # compare with checks/core_tables.json

The result has no proof value: every coefficient is checked again by the Lean kernel."""
import sys,json; from pathlib import Path; sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'zero-modes-20261223/triangle-angular-20261230'))
import angular_blocks as A
from fractions import Fraction as F
from collections import defaultdict
src=open(A.__file__).read()
# expose core-level tau/beta: patch 'point' to return them
i=src.index("    g=b.m.invariants(x)\n    def pieces(row)"); src=src[:i]+"    return tau,beta,mass\n"+src[i:]
src=src.replace("if __name__=='__main__':main()","").replace("Path(__file__)","Path(%r)"%A.__file__)
ns={'__name__':'x'}; exec(compile(src,'p','exec'),ns)
mats=ns['operators'](); xs=[tuple(map(int,s)) for s in ns['FIT']+ns['HOLD'][:1]]
res=[]
for x in xs: res.append(ns['point'](x,mats)); print(x,flush=True)
out=[]
for fam in (0,1):
    for (k,l) in ns['factors'].values().__class__ and [(ns['keys'][i],ns['keys'][j]) for i,j in ns['factors']]:
        deg=lambda a:a[1]+(0 if a[0]=='S' else 3)
        d=deg(k)+deg(l)-(2 if fam==0 else 0); ys=[r[fam][k,l] for r in res]
        p=ns['b'].m.interpolate(xs[:10],ys[:10],d//2)
        assert all(y==ns['b'].m.evaluate(p,x) for x,y in zip(xs,ys)),(fam,k,l)
        out.append(dict(family=['tau','beta'][fam],pair=[list(k),list(l)],weight=d//2,coefficients={','.join(map(str,e)):str(c) for e,c in p.items() if c}))
json.dump(out,open(sys.argv[1],'w'),indent=0); print(len(out))
