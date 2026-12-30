"""Shared anisotropic profile: compare the full donor integral with t omitted.
Floating eigensolver proposes coefficients; final rational inequality exact in inherited data."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
import json,sys
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import minimize_scalar
root=Path(sys.argv[1]).resolve()
# Reuse width evaluator up to baseline code; full integration kept for negative control comparison.
src=Path(__file__).with_name('widths.py')
g={'__file__':str(src),'__name__':'shared'}
exec(compile(src.read_text().split('baseline=json.load')[0],str(src),'exec'),g)
names=g['secs']; compute=g['compute']; quad=g['quad']; N=len(names)
code=g['newcalc'];needle="calc('t',F(1,8),'B',which='aux');"
assert code.count(needle)==1
def opt(P):
 Q={k:np.asarray(v,dtype=float) for k,v in P.items()};sc=np.sqrt(np.diag(Q['M']))
 Q={k:v/sc[:,None]/sc[None,:] for k,v in Q.items()}
 m,U=eigh(Q['M']);keep=m>1e-10
 U=U[:,keep]/np.sqrt(m[keep])
 K,L,B=[U.T@Q[k]@U for k in ('K','L','B')]
 def e(logt):t=np.exp(logt);return eigh(K+t*L+t*t*B,subset_by_index=[0,0],eigvals_only=True)[0]
 grid=np.linspace(-3,3,81); idx=np.argmin([e(z) for z in grid]);lo,hi=grid[max(0,idx-1)],grid[min(len(grid)-1,idx+1)]
 z=minimize_scalar(e,bounds=(lo,hi),method='bounded').x
 t=np.exp(z);v,c=eigh(K+t*L+t*t*B,subset_by_index=[0,0]);ww=(U@c[:,0])/sc;ww/=np.max(np.abs(ww))
 cc=[F(round(x*10**8),10**8) for x in ww];s=F(round(t**(1/3)*10**8),10**8);tt=s**3
 m=quad(P['M'],cc)
 val=(quad(P['K'],cc)+tt*quad(P['L'],cc)+tt**2*quad(P['B'],cc))/m
 return {'rank':int(sum(keep)),'ratio':float(val),'exact':str(val),'s':str(s),'co':list(map(str,cc)),'passes':val<F(20,47)}
out=[]
for a in map(F,['2','5/2','29/10','16/5','7/2','19/5','4','87/20','5','6','7']):
 par=(a,a,a,a,F(29,20))
 g['newcalc']=code; P=compute(par)
 g['newcalc']=code.replace(needle,''); R=compute(par)
 assert P==R, 't did not cancel'
 x=opt(R);x['a']=str(a);x['b']='29/20';out.append(x);print(a,x['rank'],x['ratio'],x['passes'],flush=True)
Path(sys.argv[2]).write_text(json.dumps({'sections':names,'scan':out,'all_t_free_exact':True},indent=2)+'\n')
