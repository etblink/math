"""Conditional scalar-family support search at fixed widths, no native contractions.
Use pinned exact matrices; proposal solver only. Every retained trial is checked
with rational arithmetic, all negative-search data retained. No global exclusion.
Usage: python reduced_scan.py DATA PATH_TO_PARITY_REFINE.py OUT.json
"""
from fractions import Fraction as F
from pathlib import Path
import hashlib,json,sys
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import minimize_scalar
data=Path(sys.argv[1]).resolve();src=Path(sys.argv[2]).resolve();dst=Path(sys.argv[3]).resolve()
raw=src.read_bytes();assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='114dc64c15b045a2ba16aded8c25dc44c116db9c'
sys.argv=[sys.argv[0],str(data)]
g={'__file__':str(src),'__name__':'support_search'}
exec(compile(raw.decode().split('out=[]\nfor degmax, pairs')[0],str(src),'exec'),g)
names=g['names'];deg=g['degrees'];qa=g['quad']
a0,a1,b=F(151,50),F(147,50),F(29,20);threshold=F(10,23)
result={'scope':'Inherited exact coefficient computations only; fixed widths and bounded greedy proposal search; not a lower bound on other trials','widths':list(map(str,(a0,a1,b))),'target':str(threshold),'runs':[]}
for n in [14,16]:
    basis=[(l,k) for l in names for k in range((n-deg[l])//2+1)]
    P=g['exact_mats'](a0,a1,b,basis);Q={k:np.array(v,float) for k,v in P.items()}
    sc=np.sqrt(np.diag(Q['M']));Q={k:v/sc[:,None]/sc[None,:] for k,v in Q.items()}
    print('degree',n,'basis size',len(basis),flush=True)
    def proposal(support,z0=None,exact=False):
        ids=[i for i,(l,k) in enumerate(basis) if l in support]
        qq={k:v[np.ix_(ids,ids)] for k,v in Q.items()}
        m,U=eigh(qq['M']);keep=m>1e-12;T=U[:,keep]/np.sqrt(m[keep]);K,L,B=[T.T@qq[k]@T for k in ('K','L','B')]
        def obj(z):
            t=np.exp(z);return eigh(K+t*L+t*t*B,subset_by_index=[0,0],eigvals_only=True)[0]
        if z0 is None:
            zgrid=np.linspace(-2,1,61);j=np.argmin([obj(z) for z in zgrid]);lo,hi=zgrid[max(0,j-1)],zgrid[min(len(zgrid)-1,j+1)]
        else:lo,hi=z0-.12,z0+.12
        z=minimize_scalar(obj,bounds=(lo,hi),method='bounded',options={'xatol':1e-10}).x;t=np.exp(z);val,v=eigh(K+t*L+t*t*B,subset_by_index=[0,0])
        r={'support':list(support),'approx':float(val[0]),'z':float(z),'rank_float':int(sum(keep))}
        if not exact:return r
        w=(T@v[:,0])/sc[ids];w/=np.max(np.abs(w));co=[F(0)]*len(basis)
        for i,x in zip(ids,w):co[i]=F(round(float(x)*10**14),10**14)
        s=F(round(float(t**(1/3))*10**8),10**8);tt=s**3
        M=qa(P['M'],co);assert M>0
        E=(qa(P['K'],co)+tt*qa(P['L'],co)+tt*tt*qa(P['B'],co))/M
        r.update(s=str(s),co=list(map(str,co)),exact=str(E),ratio_float=float(E),passes=E<threshold)
        return r
    support=list(names);r=proposal(support,exact=True);rec={'degree':n,'basis':basis,'initial':r,'steps':[]};result['runs'].append(rec)
    print('initial',r['ratio_float'],flush=True)
    while len(support)>1:
        trials=[proposal([l for l in support if l!=drop],r['z']) for drop in support]
        chosen=None
        for prop in sorted(trials,key=lambda q:q['approx']):
            # Recheck the best proposals exactly, but no claim about non-passing proposals
            if prop['approx']>float(threshold)+.005:break
            er=proposal(prop['support'],prop['z'],True)
            if er['passes']:chosen=er;break
        rec['steps'].append({'proposals':trials,'chosen':chosen})
        if not chosen:
            print('stopped best proposal',min(x['approx'] for x in trials),flush=True);break
        print('support',len(chosen['support']),'ratio',chosen['ratio_float'],'removed',set(support)-set(chosen['support']),flush=True)
        r=chosen;support=chosen['support']
        dst.write_text(json.dumps(result,indent=2)+'\n')
    dst.write_text(json.dumps(result,indent=2)+'\n')
