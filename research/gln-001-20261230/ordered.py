"""Reconstructed GLN-001 V verifier for pure-S nu, beta, t. Run from repo root."""
import json,sys,itertools
from collections import defaultdict
from pathlib import Path
from fractions import Fraction as F
import numpy as np
import orbit_tau as O
from orbit_tau import M,gram,add,scale,gen,genops,dterms
P=O.POW
pairs=[(p,q) for p in P for q in P if (p+q)%2==0]
xs=O.FIT+((1,4,5),(2,3,5),(1,2,6))+O.HOLD
root=Path('.')
gt=M.pinned(root,'gamma');perm=M.tables(gt,'sourcePerm');sign=M.tables(gt,'sourceSign')
seed=M.decode(M.pinned(root,'seed'));edges,tri=M.make_graph(perm,sign)
masks,_,_=M.active_masks(seed,tri);ops=M.build_ops(masks,edges)
initial=np.zeros(len(masks),dtype=np.int64);initial[np.searchsorted(masks,np.array(list(seed)))]=list(seed.values())
gamma=np.zeros((9,16,16),dtype=np.int64)
for i in range(9):
    for s in range(16):gamma[i,s,perm[i][s]]=sign[i][s]
axes=[i for i,a in M.AXES];spare=1;I3=np.eye(3,dtype=np.int64);I16=np.eye(16,dtype=np.int64)
assert spare not in axes
rows=defaultdict(list)
for r in json.loads(M.pinned(root,'manifest'))['rows']:rows[f"{r['width']},{r['degree']}"].append(r)
rows={l:r for l,r in rows.items() if all(x['seed']=='S' for x in r)}
assert len(rows)==10
def B(i,a):
    for j,h in enumerate(axes):
        E=np.zeros((3,3),dtype=np.int64);E[j,a]=1
        T=np.kron(gamma[h]@gamma[i],E)
        yield T-T.T
def projected(A,un):
    out=[]
    for f,par,c,phase in dterms(A):
        y=masks^f;dst=np.searchsorted(un,y);ii=np.flatnonzero(un[np.minimum(dst,len(un)-1)]==y)
        assert abs(c)<=2
        if len(ii):
            sg=np.where(np.bitwise_count(masks[ii]&par)%2,-c,c).astype(np.int8)
            assert len(masks)<2**31 and len(un)<2**31
            out.append((dst[ii].astype(np.int32),ii.astype(np.int32),sg,phase))
    return out
import ctypes as ct
fast="--fast" in sys.argv
if fast:
    scatter=ct.CDLL(str(Path(__file__).with_name("directional.so").resolve())).scatter
    ptr=ct.c_void_p
    scatter.argtypes=[ct.c_int,ptr,ptr,ptr,ct.c_int,ptr,ptr]
    scatter.restype=None
def apply(v,op,x,n):
    assert sum(abs(a)*2*len(o) for a,o in zip(x,op))*max(int(abs(t).max()) for t in v)<2**62
    out=np.zeros(n,dtype=np.int64),np.zeros(n,dtype=np.int64)
    for a,terms in zip(x,op):
        for dst,ii,sg,h in terms:
            if not fast:
                M.add(*out,dst,v[0][ii],v[1][ii],sg*a,h)
                continue
            assert len(ii)<2**31 and max(abs(a),int(abs(sg).max()))<32
            assert all(t.flags.c_contiguous and t.dtype==np.int64 for t in v)
            assert all(t.flags.c_contiguous for t in (dst,ii,sg))
            for j in range(2):
                target=(h+j)%2
                scatter(len(ii),dst.ctypes.data,ii.ctypes.data,sg.ctypes.data,a*(-1 if (h+j)%4>=2 else 1),v[j].ctypes.data,out[target].ctypes.data)
    return out
def spec(i,a,un):return [projected(A,un) for A in B(i,a)]
rad=[spec(i,a,masks) for a,i in enumerate(axes)]
groups=[]
for j,i in enumerate(axes):
    U,G=genops(masks,[np.kron(gamma[i]@gamma[spare],I3)])
    groups.append((j,None,len(U),G,[spec(spare,j,U)]))
for j,k in itertools.combinations(range(3),2):
    i,l=axes[j],axes[k]
    C=np.zeros((3,3),dtype=np.int64);C[j,k]=1;C[k,j]=-1
    U,G=genops(masks,[np.kron(gamma[i]@gamma[l],I3),np.kron(I16,C)])
    groups.append((j,k,len(U),G,[spec(l,j,U),spec(i,k,U)]))
print('operators ready',file=sys.stderr,flush=True)
def one(x):
    zero=(np.zeros_like(initial),np.zeros_like(initial))
    v={0:(initial,zero[1])};dr={};prev=[zero]*3
    for p in range(1,7):
        r=v[p-1];v[p]=M.step(*r,x,ops)
        dr[p]=[add(M.step(*prev[j],x,ops),M.step(*r,tuple(int(i==j) for i in range(3)),ops)) for j in range(3)]
        prev=dr[p]
    def norm(p,q):return O.N*2**((p+q)//2)
    beta=defaultdict(F);nu={};t={};mass={}
    for p,q in pairs:mass[p,q]=F(gram(v[p],v[q]),norm(p,q))
    for j,a in enumerate(x):
        for p in P:
            b=apply(v[p],rad[j],x,len(masks))
            for q in P:
                if (p,q) not in mass:continue
                nu[p,q,j]=F(a*gram(v[p],dr[q][j]),norm(p,q))
                t[p,q,j]=F(-a*gram(b,v[q]),2*norm(p,q))
                beta[p,q]-=F(gram(b,dr[q][j]),2*norm(p,q))
    for j,k,n,G,H in groups:
        a=x[j];U={q:gen(v[q],G[0],n) for q in P}
        if k is None: tang=[(U,4*a,6)]
        else:
            b=x[k];V={q:gen(v[q],G[1],n) for q in P}
            tang=[({q:add(scale(U[q],c),scale(V[q],2*d)) for q in P},4*(a*a-b*b),1) for c,d in [(a,b),(b,a)]]
        for h,(D,den,mult) in zip(H,tang):
            for p in P:
                W=apply(v[p],h,x,n)
                for q in P:
                    if (p,q) in mass:beta[p,q]+=F(mult*gram(W,D[q]),2*den*norm(p,q))
    for p,q in pairs:
        assert sum(nu[p,q,j] for j in range(3))==q*mass[p,q]
        assert sum(t[p,q,j] for j in range(3))==0
        if q==1:assert beta[p,q]==-8*mass[p,q],(p,q,beta[p,q],mass[p,q])
    z=M.invariants(x);dz=O.invgrad(x);out={}
    for l,r in itertools.product(rows,repeat=2):
        for j,a in enumerate(x):
            N=T=Bv=F(0)
            for u,w in itertools.product(rows[l],rows[r]):
                p,q=u['power'],w['power']
                if (p,q) not in mass:continue
                f=int(u['coefficient'])*int(w['coefficient'])*O.monval(u['exponents'],z)
                g=O.monval(w['exponents'],z);dg=O.mongrad(w['exponents'],z,dz[j])
                N+=f*(g*nu[p,q,j]+a*dg*mass[p,q])
                T+=f*g*t[p,q,j]
                Bv+=f*(g*beta[p,q]+sum(O.mongrad(w['exponents'],z,dz[h])*t[p,q,h]/x[h] for h in range(3)))
            out['nu',l,r,j]=N;out['t',l,r,j]=T;out['beta',l,r,j]=Bv
    return out
def recover(xs,values,rows):
    pred={}
    for f in ['nu','beta','t']:
        for l,r in itertools.product(rows,repeat=2):
            d=sum(int(k.split(',')[1]) for k in (l,r))+(2 if f=='t' else 0)
            key=f,l,r
            pred[key]={}
            if d%2:
                assert all(values[x][f,l,r,j]==0 for x in xs for j in range(3))
                continue
            samples=[]
            for x in xs:
                a=[i*i for i in x];y=[values[x][f,l,r,j] for j in range(3)]
                if f=='beta':
                    assert y[0]==y[1]==y[2]
                    samples.append([y[0]])
                else:
                    b=(y[1]-y[0])/(a[1]-a[0]);c=((y[2]-y[1])/(a[2]-a[1])-b)/(a[2]-a[0])
                    samples.append([y[0]-a[0]*b+a[0]*a[1]*c,b-(a[0]+a[1])*c,c])
            for g,col in enumerate(zip(*samples)):
                k=d//2-g
                if k<0:
                    assert not any(col)
                    continue
                poly=M.interpolate(xs[:-2],col[:-2],k)
                assert all(M.evaluate(poly,x)==v for x,v in zip(xs[-2:],col[-2:]))
                for e,c in poly.items():
                    if c:
                        if f!='beta' and g==0:assert e[2]>0
                        pred[key][g,*e]=c
    rec=json.loads(M.pinned(root,'records'))['records']
    report={}
    for f in ['nu','beta','t']:
        result={};nz=nc=0
        for a in rec[f]:
            l,r=a['pair']
            if l not in rows or r not in rows:continue
            expected={(c['G_power'],*c['exponents']):F(c['coefficient']) for c in a.get('coefficients',[])}
            assert pred[f,l,r]==expected,(f,l,r)
            result[l+'|'+r]={','.join(map(str,k)):str(v) for k,v in pred[f,l,r].items()}
            nz+=bool(expected);nc+=len(expected)
            if f=='t':assert expected=={k:-v for k,v in pred[f,r,l].items()}
        assert len(result)==100
        assert any(pred[f,l,r]!=pred[f,r,l] for l,r in itertools.product(rows,repeat=2))
        report[f]=dict(records=len(result),nonzero=nz,coefficients=nc,polynomials=result)
    print(json.dumps(dict(fit=xs[:-2],holdouts=xs[-2:],inputs=M.INPUTS,results=report),indent=2))
if __name__=='__main__':
    values={}
    for x in xs:
        values[x]=one(x)
        print(x,file=sys.stderr,flush=True)
        if fast and x==xs[0]:
            fast=False
            assert values[x]==one(x)
            fast=True
            print('NumPy/scatter full first fixture agrees',file=sys.stderr,flush=True)
    recover(xs,values,rows)
