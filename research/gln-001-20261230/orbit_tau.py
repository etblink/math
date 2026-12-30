"""Orbit-tangent exact kinetic Gram reconstruction for the pure-S sections.
Imports the pinned main-branch moments.py literal decoder and diagonal graph.
No frozen tau record used before the reconstruction.
"""
import argparse, itertools, json, sys
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import numpy as np
import moments as M

FIT=((1,2,3),(1,2,4),(1,3,4),(2,3,4),(1,2,5),(1,3,5))
HOLD=((2,4,5),(1,3,6))
POW=(1,2,3,4,6)
PAIRS=[(p,q) for p in POW for q in POW if p<=q and (p+q)%2==0]
N=8072064

def dot(a,b):
    # Signed radix limbs: bound every int64 dot before evaluation.
    if not len(a): return 0
    aa=int(np.abs(a).max());bb=int(np.abs(b).max())
    if aa*bb*len(a)<2**63: return int(np.dot(a,b))
    radix=1<<20
    assert len(a)*(radix-1)**2<2**63
    def limbs(v,m):
        while m>=radix:
            yield v%radix
            v=v//radix; m=m//radix+1
        yield v
    return sum(int(np.dot(u,v))*radix**(i+j)
               for i,u in enumerate(limbs(a,aa)) for j,v in enumerate(limbs(b,bb)))
def gram(v,w):return dot(v[0],w[0])+dot(v[1],w[1])
def scale(v,n):
    assert all(int(np.abs(a).max())*abs(n)<2**63 for a in v)
    return tuple(a*n for a in v)
def add(v,w):
    assert all(int(np.abs(a).max())+int(np.abs(b).max())<2**63 for a,b in zip(v,w))
    return tuple(a+b for a,b in zip(v,w))

def majorana(s,a,t,b,c):
    # c gamma_{s,a} gamma_{t,b}, gamma = sqrt(2)*theta.
    u=3*(s//2)+a;v=3*(t//2)+b;k=s%2;l=t%2
    return ((1<<u)^(1<<v),((1<<(v+l))-1)^((1<<(u+k))-1),
            c*(-1 if v<u+k else 1),(k+l)%4)
def dterms(mat):
    # D(M)=sum_{i<j} M_ij gamma_i gamma_j for skew M.
    assert np.array_equal(mat,-mat.T)
    return [majorana(i//3,i%3,j//3,j%3,int(mat[i,j]))
            for i,j in zip(*np.nonzero(np.triu(mat,1)))]

def genops(masks, mats):
    terms=[dterms(m) for m in mats]
    flips=sorted(set(t[0] for ts in terms for t in ts))
    union=np.unique(np.concatenate([masks^f for f in flips]))
    dst={f:np.searchsorted(union,masks^f) for f in flips}
    res=[]
    for ts in terms:
        out=[]
        for f,par,c,phase in ts:
            sg=np.where(np.bitwise_count(masks&par)%2,-c,c).astype(np.int64)
            out.append((dst[f],sg,phase))
        res.append(out)
    return union,res

def gen(v,ops,n):
    r,i=v
    assert (int(np.abs(r).max())+int(np.abs(i).max()))*len(ops)<2**60
    out=np.zeros(n,dtype=np.int64),np.zeros(n,dtype=np.int64)
    for dst,sg,phase in ops:M.add(*out,dst,r,i,sg,phase)
    return out

def invgrad(x):
    a,b,c=(v*v for v in x)
    return [(2*x[i],2*x[i]*(a+b+c-x[i]**2),2*x[i]*np.prod([x[j]**2 for j in range(3) if i!=j]).item()) for i in range(3)]
def monval(e,z):return M.prod(t**k for t,k in zip(z,e))
def mongrad(e,z,d):
    return sum(k*d[j]*monval(tuple(t-(i==j) for i,t in enumerate(e)),z) for j,k in enumerate(e) if k)

def one(x,initial,ops,groups,rows):
    # Powers K^p w, and their three radial derivatives.
    zero=(np.zeros_like(initial),np.zeros_like(initial))
    v={0:(initial,zero[1])};dr={};prev=[zero]*3
    for p in range(1,7):
        r=v[p-1];v[p]=M.step(*r,x,ops)
        now=[]
        for j in range(3):
            unit=tuple(int(i==j) for i in range(3))
            now.append(add(M.step(*prev[j],x,ops),M.step(*r,unit,ops)))
        dr[p]=now;prev=now
    tang={pq:F(0) for pq in PAIRS}
    for j,k,mult,den,gens,kind in groups:
        # For spare row, 6 equal contributions by the SO(6) stabilizer.
        # Paired active rows: solve the two-by-two spatial/colour tangent system.
        n=len(den);a=x[j]
        U={p:gen(v[p],gens[0],n) for p in POW}
        if kind=='spare':
            for pq in PAIRS:tang[pq]+=F(mult*gram(U[pq[0]],U[pq[1]]),16*a*a)
        else:
            b=x[k];V={p:gen(v[p],gens[1],n) for p in POW}
            # derivative numerators with common denominator 4*(a*a-b*b).
            # Real vector actions are -D_sp/4 and -D_col/2.
            L={p:add(scale(U[p],a),scale(V[p],2*b)) for p in POW}
            R={p:add(scale(U[p],b),scale(V[p],2*a)) for p in POW}
            for pq in PAIRS:
                p,q=pq;tang[pq]+=F(gram(L[p],L[q])+gram(R[p],R[q]),16*(a*a-b*b)**2)
    # Core tangential Gram normalized, and full section radial derivatives.
    tang={pq:h/F(N*2**(sum(pq)//2)) for pq,h in tang.items()}
    assert all(tang[p,p]>=0 for p in POW)
    z=M.invariants(x);dz=invgrad(x)
    sr={}
    for l,rs in rows.items():
        # combine powers before dot; huge physical row coefficients require
        # fraction contraction at the small core-Gram level, not array scaling.
        sr[l]=[(r['power'],int(r['coefficient']),monval(r['exponents'],z),[mongrad(r['exponents'],z,t) for t in dz]) for r in rs]
    cache={}
    def core(p,q,j,t,u):
        key=(p,q,j,t,u)
        if key not in cache:
            v1=dr[p][j] if t else v[p];v2=dr[q][j] if u else v[q]
            cache[key]=F(gram(v1,v2),N*2**((p+q)//2))
        return cache[key]
    values={}
    for l,q in itertools.combinations_with_replacement(rows,2):
        if (int(l.split(',')[1])+int(q.split(',')[1]))%2:
            values[l,q]=F(0);continue
        h=F(0)
        for p,c,f,df in sr[l]:
            for r,e,g,dg in sr[q]:
                k=f*g*tang[tuple(sorted((p,r)))]
                for j in range(3):
                    k+=f*g*core(p,r,j,1,1)+df[j]*dg[j]*core(p,r,j,0,0)+f*dg[j]*core(p,r,j,1,0)+df[j]*g*core(p,r,j,0,1)
                h+=c*e*k
        values[l,q]=h
    # Exact PSD control of reconstructed tangent Gram (all principal minors).
    def det(a):
        a=[list(r) for r in a];out=F(1)
        for j in range(len(a)):
            w=next((i for i in range(j,len(a)) if a[i][j]),None)
            if w is None:return F(0)
            if w!=j:a[j],a[w]=a[w],a[j];out=-out
            q=a[j][j];out*=q
            for i in range(j+1,len(a)):
                f=a[i][j]/q
                for k in range(j+1,len(a)):a[i][k]-=f*a[j][k]
                a[i][j]=0
        return out
    count=0
    for pp in ((1,3),(2,4,6)):
        for k in range(1,len(pp)+1):
            for s in itertools.combinations(pp,k):
                assert det([[tang[tuple(sorted((p,q)))] for q in s] for p in s])>=0
                count+=1
    full={pq:tang[pq]+sum(core(*pq,j,1,1) for j in range(3)) for pq in PAIRS}
    return values,full,count

def main():
    p=argparse.ArgumentParser();p.add_argument('--root',type=Path,default=Path('.'));p.add_argument('--probe',action='store_true');args=p.parse_args()
    gt=M.pinned(args.root,'gamma');perm=M.tables(gt,'sourcePerm');sign=M.tables(gt,'sourceSign')
    seed=M.decode(M.pinned(args.root,'seed'));edges,tri=M.make_graph(perm,sign)
    masks,_,_=M.active_masks(seed,tri);ops=M.build_ops(masks,edges)
    initial=np.zeros(len(masks),dtype=np.int64);initial[np.searchsorted(masks,np.array(list(seed)))]=list(seed.values())
    gamma=np.zeros((9,16,16),dtype=np.int64)
    for i in range(9):
        for s in range(16):gamma[i,s,perm[i][s]]=sign[i][s]
    assert np.array_equal(gamma,gamma.transpose(0,2,1))
    axes=[i for i,a in M.AXES];spare=next(i for i in range(9) if i not in axes);I3=np.eye(3,dtype=np.int64);I16=np.eye(16,dtype=np.int64)
    groups=[]
    for j,i in enumerate(axes):
        # all spare rows by stabilizer; independent first-power sign check below
        U,G=genops(masks,[np.kron(gamma[i]@gamma[spare],I3)])
        groups.append((j,spare,6,U,G,'spare'))
    for j,k in itertools.combinations(range(3),2):
        i,l=axes[j],axes[k]
        C=np.zeros((3,3),dtype=np.int64);C[j,k]=1;C[k,j]=-1
        U,G=genops(masks,[np.kron(gamma[i]@gamma[l],I3),np.kron(I16,C)])
        groups.append((j,k,1,U,G,'pair'))
    # Confirm tangent signs on the entire literal K w, not merely its norm.
    # Direct off-diagonal K_{ia} independently uses the literal unpaired terms.
    def direct(i,a):
        out=defaultdict(lambda:[0,0])
        for m,c in seed.items():
            for s in range(16):
                T=M.term(perm,sign,i,a,s);z=c*M.scalar_amp(T,m)
                q=out[m^T[2]];q[0]+=int(z.real);q[1]+=int(z.imag)
        return {m:tuple(v) for m,v in out.items() if any(v)}
    def asdict(U,v):return {int(m):(int(a),int(b)) for m,a,b in zip(U,*v) if a or b}
    def comb(a,b,k,l):
        return {m:q for m in a.keys()|b.keys() if any(q:=tuple(k*x+l*y for x,y in zip(a.get(m,(0,0)),b.get(m,(0,0)))))}
    x=FIT[0];w=(initial,np.zeros_like(initial));v=M.step(*w,x,ops)
    controls=0
    for j,k,_,U,G,kind in groups:
        A=asdict(U,gen(v,G[0],len(U)))
        if kind=='spare':
            expect=comb(direct(k,j),{},-4*x[j],0)
        else:
            d1=direct(axes[k],j);d2=direct(axes[j],k)
            expect=comb(d1,d2,-4*x[j],4*x[k])
            B=asdict(U,gen(v,G[1],len(U)))
            assert B==comb(d2,d1,-2*x[j],2*x[k]),('colour sign',j,k)
            controls+=1
        assert A==expect,('spatial sign',j,k)
        assert A and A!=comb(expect,{},-1,0)
        controls+=1
    rows=defaultdict(list)
    for r in json.loads(M.pinned(args.root,'manifest'))['rows']:rows[f"{r['width']},{r['degree']}"].append(r)
    rows={l:r for l,r in rows.items() if all(x['seed']=='S' for x in r)}
    assert len(rows)==10
    xs=(FIT[0],) if args.probe else (*FIT,*HOLD)
    values={};tg={};psd=0
    for x in xs:
        v,t,c=one(x,initial,ops,groups,rows);values[x]=v;tg[x]=t;psd+=c
        print(f'fixture {x}: {len(v)} section pairs, {c} PSD minors',file=sys.stderr,flush=True)
    if args.probe:
        print(json.dumps({str(k):str(v) for k,v in values[x].items()},indent=2));return
    polys={}
    for l,r in values[FIT[0]]:
        d=sum(int(k.split(',')[1]) for k in (l,r))-2
        if d%2:
            assert all(values[x][l,r]==0 for x in xs);polys[l,r]={};continue
        pol=M.interpolate(FIT,[values[x][l,r] for x in FIT],d//2)
        assert all(M.evaluate(pol,x)==values[x][l,r] for x in HOLD)
        polys[l,r]={e:c for e,c in pol.items() if c}
    core_polys={}
    for p,q in PAIRS:
        k=(p+q-2)//2
        pol=M.interpolate(FIT,[tg[x][p,q] for x in FIT],k)
        assert all(M.evaluate(pol,x)==tg[x][p,q] for x in HOLD)
        core_polys[p,q]={e:c for e,c in pol.items() if c}
    assert core_polys[1,1]=={(0,0,0):F(720)}
    assert core_polys[1,3]=={(1,0,0):F(159680,3)}
    assert core_polys[2,2]=={(1,0,0):F(204160,3)}
    # Only now use archived tau values.
    rec=json.loads(M.pinned(args.root,'records'))['records']['tau']
    checks=[]
    for r in rec:
        a,b=r['pair'];key=(a,b) if (a,b) in polys else (b,a)
        if key not in polys:continue
        expected={tuple(c['exponents']):F(c['coefficient']) for c in r.get('coefficients',[])}
        assert polys[key]==expected,(key,polys[key],expected)
        checks.append({'pair':[a,b],'coefficients':{','.join(map(str,e)):str(c) for e,c in polys[key].items()}})
    assert len(checks)==55
    print(json.dumps({'fit':FIT,'holdout':HOLD,'input_git_blobs':{v[0]:v[1] for v in M.INPUTS.values()},'first_power_tangent_sign_checks':controls,'tangent_PSD_principal_minors':psd,'core_tau':{','.join(map(str,pq)):{','.join(map(str,e)):str(c) for e,c in pol.items()} for pq,pol in core_polys.items()},'fixture_values':{','.join(map(str,x)):{'|'.join(k):str(v) for k,v in values[x].items()} for x in xs},'checks':checks,'coefficient_count':sum(len(c['coefficients']) for c in checks)},indent=2))
if __name__=='__main__':main()
