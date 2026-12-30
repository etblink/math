"""Exact generic-diagonal tau and beta pilot via infinitesimal equivariance.

No differentiation of 48-Majorana words off the diagonal. The three radial
directions use polynomial derivatives; angular directions use bilinear rotation
and color matrices on the raw triangle-supported fields.
"""
import argparse,json,sys,hashlib,time
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as F
from collections import defaultdict,Counter
from math import prod,gcd
import numpy as np
from scipy.sparse import coo_matrix
FIT=("123","124","134","234","125","135","235","126","245","136")
HOLD=("236","145")
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--root',type=Path,default=Path('.'));ap.add_argument('--phi-coefficients',type=Path,required=True);ap.add_argument('--h3-coefficients',type=Path,required=True);ap.add_argument('--pilot',action='store_true');args=ap.parse_args()
    sys.path.insert(0,str(args.root/'research/zero-modes-20261223/triangle-moments-20261230'))
    import moments as m
    p=m.tables(m.pinned(args.root,'gamma'),'sourcePerm');s=m.tables(m.pinned(args.root,'gamma'),'sourceSign');seed=m.decode(m.pinned(args.root,'seed'))
    edges,g=m.make_graph(p,s);masks,_,_=m.active_masks(seed,g);ops=m.build_ops(masks,edges)
    v=np.zeros(len(masks),dtype=np.int64);v[np.searchsorted(masks,list(seed))]=list(seed.values())
    data={'S':{(0,0,0):np.stack([v,np.zeros_like(v)])}}
    for fam,path in [('Phi',args.phi_coefficients),('H3',args.h3_coefficients)]:
        d=np.load(path);data[fam]={}
        for mon in d.files:
            w=d[mon];idx=np.searchsorted(masks,w[0]);assert np.array_equal(masks[idx],w[0])
            z=np.zeros((2,len(masks)),dtype=np.int64);z[:,idx]=w[1:];data[fam][tuple(map(int,mon))]=z
    G=[]
    for i in range(9):
        M=np.zeros((16,16),dtype=np.int64);M[np.arange(16),p[i]]=s[i];G.append(M)
    E=[]
    for a in range(3):
        M=np.zeros((3,3),dtype=np.int64);M[(a+1)%3,(a+2)%3]=1;M[(a+2)%3,(a+1)%3]=-1;E.append(M)
    eye=np.eye(3,dtype=np.int64);axes=(8,7,0)
    M={(i,a):np.kron(G[i],E[a]) for i,a in product(range(9),range(3))}
    def rowmat(i,j):return np.kron(G[i]@G[j],eye)
    def colmat(d,c):
        A=np.zeros((3,3),dtype=np.int64);A[d,c]=1;A[c,d]=-1
        return np.kron(np.eye(16,dtype=np.int64),A)
    def comm(a,b):return a@b-b@a
    def bmat(x,e):
        j,c=e;T=np.zeros((48,48),dtype=np.int64)
        for a,i in enumerate(axes):
            S=np.zeros((3,3),dtype=np.int64);S[a,c]=1
            Fmat=np.kron(G[i]@G[j],S);T+=x[a]*(Fmat-Fmat.T)
        return T
    def zmat(x):return sum(x[a]*M[i,a] for a,i in enumerate(axes))
    def bnd(v):return int(abs(v).max()) if v.size else 0
    def add(ts):
        ts=list(ts);assert sum(abs(c)*bnd(w) for c,w in ts)<2**63
        return sum(c*w for c,w in ts)
    def norm(a,ds):
        sc=gcd(*(int(x) for w in (a,*ds) for x in w.flat)) or 1
        return a//sc,[d//sc for d in ds],sc
    def der(e,x,j):
        if not e[j]:return 0
        return e[j]*prod(t**(d-(k==j)) for k,(d,t) in enumerate(zip(e,x)))
    rows=defaultdict(list)
    for r in json.loads(m.pinned(args.root,'manifest'))['rows']:rows[f"{r['width']},{r['degree']}"].append(r)
    labels=sorted(rows);keys=sorted({(r["seed"],r["power"]) for rs in rows.values() for r in rs});ix={k:i for i,k in enumerate(keys)};nk=len(keys)
    def degree(k):return k[1]+(3 if k[0]!="S" else 0)
    def normalizer(k,l):
        a,p=k;b,q=l;n=p+q+(a!="S")+(b!="S")
        assert not n%2
        return 8072064*2**(n//2)*2640**((a=="H3")+(b=="H3"))
    def field_values(x):
        vals={};dvals={};scales={}
        for f,cs in data.items():
            a=add((prod(t**d for t,d in zip(x,e)),v) for e,v in cs.items())
            ds=[add((der(e,x,j),v) for e,v in cs.items()) for j in range(3)]
            a,ds,scale=norm(a,ds)
            for power in range(max(k for ff,k in keys if ff==f)+1):
                if (f,power) in ix:
                    vals[f,power]=a;dvals[f,power]=ds;scales[f,power]=scale
                if power<max(k for ff,k in keys if ff==f):
                    na=np.stack(m.step(*a,x,ops))
                    nd=[add(((1,np.stack(m.step(*ds[j],x,ops))),(1,np.stack(m.step(*a,tuple(int(k==j) for k in range(3)),ops))))) for j in range(3)]
                    a,ds,k=norm(na,nd);scale*=k
        return np.stack([vals[k] for k in keys],axis=-1),[np.stack([dvals[k][j] for k in keys],axis=-1) for j in range(3)],scales
    # Build exact grouped sparse bilinear maps, no full fermionic carrier arrays.
    def terms(M):
        assert np.array_equal(M.T,-M)
        ts=defaultdict(list)
        for I,J in zip(*np.nonzero(np.triu(M,1))):
            s,c=divmod(int(I),3);t,d=divmod(int(J),3)
            u=3*(s//2)+c;v=3*(t//2)+d;k=s%2;l=t%2
            par=((1<<(v+l))-1)^((1<<(u+k))-1)
            f=(1<<u)^(1<<v);coeff=int(M[I,J])*(-1 if v<u+k else 1)
            ts[f].append((par,coeff,(k+l)%4))
        return ts
    def coeffs(ts):
        out={}
        for f,ps in ts.items():
            rr=np.zeros(len(masks),dtype=np.int64);ii=np.zeros_like(rr)
            for par,c,phase in ps:
                sg=np.where(np.bitwise_count(masks&par)%2,-c,c)
                if phase==0:rr+=sg
                elif phase==1:ii+=sg
                elif phase==2:rr-=sg
                else:ii-=sg
            if np.any(rr) or np.any(ii):out[f]=(rr,ii)
        return out
    def operators(mats,include_base=False):
        cs=[coeffs(terms(A)) for A in mats]
        fset={f for C in cs for f in C};fset|={0} if include_base else set()
        dest=np.unique(np.concatenate([masks^f for f in sorted(fset)]))
        maps={f:np.searchsorted(dest,masks^f).astype(np.int32) for f in fset}
        src=np.arange(len(masks),dtype=np.int32)
        def sparse(C,t):
            rs=[];qs=[];vs=[]
            for f,cs in C.items():
                v=cs[t];ok=v!=0
                rs.append(maps[f][ok]);qs.append(src[ok]);vs.append(v[ok])
            if not rs:return coo_matrix((len(dest),len(masks)),dtype=np.int64).tocsr()
            mat=coo_matrix((np.concatenate(vs),(np.concatenate(rs),np.concatenate(qs))),shape=(len(dest),len(masks)),dtype=np.int64).tocsr()
            return mat
        def apply(A,k):
            # Each input coefficient may hit each output at most once per flip.
            C=cs[k];assert 2*bnd(A)*sum(max(bnd(c[0]),bnd(c[1])) for c in C.values())<2**63
            r=sparse(C,0);i=sparse(C,1)
            return np.stack([r@A[0]-i@A[1],r@A[1]+i@A[0]])
        def embed(A):
            ret=np.zeros((2,len(dest),nk),dtype=np.int64);ret[:,maps[0],:]=A;return ret
        return apply,embed,len(dest)
    # Exact bilinear sums. Split large entries into limbs, with certified
    # int64 partial sums, then combine in Python integers.
    def gram(A,B):
        A=A.reshape(-1,nk);B=B.reshape(-1,nk);assert A.shape==B.shape
        keep=np.any(A,axis=1)&np.any(B,axis=1);A=A[keep];B=B[keep];n=A.shape[0]
        if bnd(A)*bnd(B)*n<2**63:return np.einsum("ki,kj->ij",A,B,optimize=False).astype(object)
        bits=20
        assert n*(1<<bits)**2<2**63
        def limbs(A):
            out=[]
            while bnd(A)>=(1<<bits):
                # balanced residues, including negative integer entries.
                low=((A&((1<<bits)-1))+(1<<(bits-1)))&((1<<bits)-1)
                low=low-(1<<(bits-1))
                assert bnd(A)+(1<<bits)<2**63
                out.append(low);A=(A-low)>>bits
            out.append(A)
            return out
        aa,bb=limbs(A),limbs(B);res=np.zeros((nk,nk),dtype=object)
        for i,a in enumerate(aa):
            for j,b in enumerate(bb):
                assert bnd(a)*bnd(b)*n<2**63
                res+=np.einsum("ki,kj->ij",a,b,optimize=False).astype(object)*(1<<(bits*(i+j)))
        return res
    def scaled(mat,scales,fac=F(1)):
        return {(k,l):F(int(mat[i,j])*scales[k]*scales[l],normalizer(k,l))*fac
                for i,k in enumerate(keys) for j,l in enumerate(keys) if (degree(k)+degree(l))%2==0}
    def merge(A,B,mult=1):
        for k,v in B.items():A[k]+=mult*v
    def scalars(x):
        return m.invariants(x),[(2*x[j],2*x[j]*sum(x[k]**2 for k in range(3) if k!=j),2*x[j]*prod(x[k]**2 for k in range(3) if k!=j)) for j in range(3)]
    def rowfac(r,g,dg,j=None):
        fac=int(r["coefficient"]);e=r["exponents"]
        if j is None:return fac*prod(t**k for t,k in zip(g,e))
        return fac*sum(e[k]*dg[j][k]*prod(g[i]**(e[i]-(i==k)) for i in range(3)) for k in range(3) if e[k])
    values=defaultdict(list);sizes=[];pointlist=("123",) if args.pilot else (*FIT,*HOLD)
    for pt in pointlist:
        t0=time.monotonic();x=tuple(map(int,pt));g,dg=scalars(x);A,ds,scales=field_values(x)
        tau=defaultdict(F);beta=defaultdict(F)
        # Verify generator conventions by matrix commutators on the Y field.
        X=zmat(x)
        for a,i in enumerate(axes):
            assert np.array_equal(comm(rowmat(1,i),X),2*x[a]*M[1,a])
        for d,c in combinations(range(3),2):
            i,j=axes[d],axes[c]
            assert np.array_equal(comm(rowmat(i,j),X),2*(x[c]*M[i,c]-x[d]*M[j,d]))
            assert np.array_equal(comm(colmat(c,d),X),x[d]*M[i,c]-x[c]*M[j,d])
        mass=scaled(gram(A,A),scales);rgram=[];bgram=[]
        for a,i in enumerate(axes):
            # Radial direction: derivative of the polynomial core plus the scalar row factor.
            merge(tau,scaled(gram(ds[a],ds[a]),scales))
            rgram.append(scaled(gram(A,ds[a]),scales))
            app,embed,nout=operators([bmat(x,(i,a))],True);BA=app(A,0)
            merge(beta,scaled(gram(BA,embed(ds[a])),scales,F(-1,2)))
            bgram.append(scaled(gram(BA,embed(A)),scales,F(-1,2)))
            sizes.append(nout)
        print(pt,"radial",round(time.monotonic()-t0,2),file=sys.stderr)
        # Six unused spatial axes are equivalent by the stabilizer of the diagonal,
        # for each active color. Use one representative spare row (index 1).
        for a,i in enumerate(axes):
            app,embed,nout=operators([rowmat(1,i),bmat(x,(1,a))]);RA=app(A,0);BA=app(A,1)
            merge(tau,scaled(gram(RA,RA),scales,F(6,16*x[a]**2)))
            merge(beta,scaled(gram(BA,RA),scales,F(-6,8*x[a])))
            sizes.append(nout)
        print(pt,"spare directions",round(time.monotonic()-t0,2),file=sys.stderr)
        for d,c in combinations(range(3),2):
            i,j=axes[d],axes[c];den=4*(x[c]**2-x[d]**2);assert den
            mats=[rowmat(i,j),colmat(c,d),bmat(x,(i,c)),bmat(x,(j,d))]
            app,embed,nout=operators(mats);RA=app(A,0);CA=app(A,1)
            U=add(((x[c],RA),(-2*x[d],CA)));V=add(((x[d],RA),(-2*x[c],CA)))
            merge(tau,scaled(gram(U,U),scales,F(1,den**2)))
            merge(tau,scaled(gram(V,V),scales,F(1,den**2)))
            merge(beta,scaled(gram(app(A,2),U),scales,F(-1,2*den)))
            merge(beta,scaled(gram(app(A,3),V),scales,F(-1,2*den)))
            sizes.append(nout)
        print(pt,"angular",round(time.monotonic()-t0,2),file=sys.stderr)
        for l,r in product(labels,repeat=2):
            t=b=F(0)
            if (int(l.split(',')[1])+int(r.split(',')[1]))%2==0:
                for u,v in product(rows[l],rows[r]):
                    k=(u["seed"],u["power"]);q=(v["seed"],v["power"])
                    a=rowfac(u,g,dg);c=rowfac(v,g,dg)
                    t+=a*c*tau[k,q];b+=a*c*beta[k,q]
                    for j in range(3):
                        da=rowfac(u,g,dg,j);dc=rowfac(v,g,dg,j)
                        t+=da*dc*mass[k,q]+da*c*rgram[j][k,q]+a*dc*rgram[j][q,k]
                        b+=a*dc*bgram[j][k,q]
            values["tau",l,r].append(t);values["beta",l,r].append(b)
        for l,r in product(labels,repeat=2):assert values["tau",l,r][-1]==values["tau",r,l][-1]
    # Values are independent of archived coefficients. Pilot checks all 392
    # records at a single generic point; full run interpolates before compare.
    records=json.loads(m.pinned(args.root,'records'))["records"];out=[];counts=Counter();coeffs=Counter()
    xs=[tuple(map(int,x)) for x in pointlist]
    for fam in ("tau","beta"):
        for r in records[fam]:
            l,q=r["pair"];ys=values[fam,l,q];d=r["degree"]
            expected={tuple(a["exponents"]):F(a["coefficient"]) for a in r.get("coefficients",[])}
            if args.pilot:
                assert ys[0]==m.evaluate(expected,xs[0]),(fam,l,q,ys[0],m.evaluate(expected,xs[0]))
                poly={}
            elif d%2:
                assert not any(ys);poly={}
            else:
                poly={e:c for e,c in m.interpolate(xs[:len(FIT)],ys[:len(FIT)],d//2).items() if c}
                assert all(m.evaluate(poly,x)==y for x,y in zip(xs,ys))
            if not args.pilot:assert poly==expected,(fam,l,q,poly,expected)
            counts[fam]+=1;coeffs[fam]+=len(poly)
            out.append({"family":fam,"pair":[l,q],"degree":d,**({"value":str(ys[0])} if args.pilot else {"coefficients":{','.join(map(str,e)):str(c) for e,c in poly.items()}})})
    print(json.dumps({"pilot":args.pilot,"points":pointlist,"fit":FIT,"holdouts":HOLD,"max_sparse_output_union":max(sizes),"family_records":dict(counts),"nonzero_coefficients":dict(coeffs),"records":out},indent=2))
if __name__=="__main__":main()
