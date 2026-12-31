"""Evaluate FIXED52 tau and beta using symmetric four-block coordinates.
Run on pinned repository sources with assertions enabled. Python 3.10+, numpy 2+, scipy.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, combinations, combinations_with_replacement as sorted_tuples
import argparse
from pathlib import Path
from math import factorial, prod
import hashlib, json, sys
import numpy as np
from scipy.sparse import coo_matrix

ZDIR = Path(__file__).resolve().parents[1]
TOOLS = ZDIR.parent / 'zero-modes-claude-mixed-20261230/tools'
def pinned(path, sha):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == sha, path
    return raw

pinned(TOOLS/'blocks.py','b567946462b426d8145f6130541453efc618bc78996207edf60cf6a154ef4dcb')
pinned(TOOLS/'triangle_frame.json','21e4bfbd70ec7b053cd9c55a26cc445d48927678c9a8346a08e0afcb19cb12ad')
pinned(ZDIR/'triangle-moments-20261230/moments.py','2b3e409a3f448d253c83473dd2fe233f8121e746289e4fff3c20e07ad53a6597')
sys.path.insert(0,str(TOOLS))
import blocks as b
AX=b.AX
ORDER=sum(b.V,[])
assert sorted(ORDER)==list(range(24))
inversions={(i,j) for i in range(24) for j in range(i+1,24) if ORDER.index(i)>ORDER.index(j)}
assert inversions ^ set(b.inv) == {(3*j+c,12+3*j) for j in range(4) for c in (1,2)}
assert b.ph==b.ph[:2]*4
S=[[a+8*c for a,c in b.Ns[k]] for k in range(7)]
assert sorted(sum(S,[]))==list(range(64))
G=[]
for i in range(9):
    M=np.zeros((16,16),dtype=np.int64)
    M[np.arange(16),b.p[i]]=b.s[i]
    G.append(M)
def unit(k,l):
    a=np.zeros((3,3),dtype=np.int64)
    a[k,l]=1
    return a
def R(i,j): return np.kron(G[i]@G[j],np.eye(3,dtype=np.int64))
def C(i,j): return np.kron(np.eye(16,dtype=np.int64),unit(i,j)-unit(j,i))
def B(i,c,a):
    f=np.kron(G[AX[a]]@G[i],unit(a,c))
    return f-f.T
def gauge(z,n):
    # Two within-block inversions missing from the stored reorder list.
    delta = sum(((z>>(6*j+3))&1) * ((z>>(6*j+4))&3).bit_count() for j in range(n))
    return (2*delta+sum(b.ph[j][(z>>(3*j))&7] for j in range(2*n)))%4
def local_terms(M,spare):
    """D(M) in grouped Jordan-Wigner order. Each term has even parity."""
    assert np.array_equal(M,-M.T)
    groups=[[] for _ in range(2 if spare else 4)]
    n=2 if spare else 1
    for I,J in zip(*np.nonzero(np.triu(M,1))):
        def index(I):
            s,c=divmod(int(I),3)
            return ORDER.index(3*(s//2)+c),s%2
        u,k=index(I)
        v,l=index(J)
        j=u//(6*n)
        assert j==v//(6*n)
        u%=6*n
        v%=6*n
        par=((1<<(v+l))-1)^((1<<(u+k))-1)
        amp=int(M[I,J])*(-1 if v<u+k else 1)
        groups[j].append(((1<<u)^(1<<v),par,amp,k+l))
    return groups
def local_table(ts,spare):
    n=2 if spare else 1
    table=defaultdict(Counter)
    for q in range(1<<(6*n)):
        for flip,par,amp,h in ts:
            r=q^flip
            p=(h+gauge(q,n)-gauge(r,n))%4
            table[r][q,p%2]+=amp*(-1 if ((par&q).bit_count()+p//2)%2 else 1)
    return {r:{k:v for k,v in row.items() if v} for r,row in table.items() if any(row.values())}
def local(M,spare):
    tables=[local_table(ts,spare) for ts in local_terms(M,spare)]
    assert all(t==tables[0] for t in tables)
    return tables[0]

def size(x):
    return int(np.max(np.abs(x))) if x.size else 0

def lin(*pairs):
    assert sum(abs(int(c))*size(x) for c,x in pairs)<2**63
    return sum(int(c)*x for c,x in pairs)

def sp(rows,cols,terms):
    a,q,c=[],[],[]
    for i,j,k in terms:
        a.append(i)
        q.append(j)
        c.append(k)
    M=coo_matrix((np.array(c,dtype=np.int64),(a,q)),shape=(rows,cols)).tocsr()
    M.eliminate_zeros()
    M.bound=int(abs(M).sum(axis=1).max())
    return M

def apply(M,x):
    assert M.bound*size(x)<2**63
    return M@x

def mult(q):
    return factorial(len(q))//prod(factorial(x) for x in Counter(q).values())

def occ(q):
    assert len({a.bit_count() for a in q})==1
    return q[0].bit_count()

# Per-block states are sorted as six-bit integers, independent of the Sk row order.
Q=[q for states in S for q in sorted_tuples(sorted(states),4)]
IDX={q:i for i,q in enumerate(Q)}
W=np.array([mult(q) for q in Q],dtype=np.int64)
KIND=np.array([occ(q) for q in Q])
assert len(Q)==15229 and sum(W)==sum(len(x)**4 for x in S)
P=[(h,l) for k in range(6) for h in sorted_tuples(sorted(S[k+1]),2)
    for l in sorted_tuples(sorted(S[k]),2)]
WP=np.array([2*mult(h)*mult(l) for h,l in P],dtype=np.int64)
assert len(P)==55482 and sum(WP)==2*sum(len(x)**2*len(y)**2 for x,y in zip(S,S[1:]))

def active_entries(t):
    for i,q in enumerate(Q):
        for j,r in enumerate(q):
            for (src,h),v in t.get(r,{}).items():
                assert src.bit_count()==r.bit_count()
                yield i,IDX[tuple(sorted(q[:j]+(src,)+q[j+1:]))],v,h

def spare_entries(t):
    swap=lambda x:(x>>6)+64*(x%64)
    for r,row in t.items():
        for (q,h),v in row.items():
            if (q%64).bit_count()==(q>>6).bit_count():
                assert t[swap(r)][swap(q),h]==v
                assert (r%64).bit_count()==(r>>6).bit_count()
                assert abs((r%64).bit_count()-(q%64).bit_count())==1
    for i,(high,low) in enumerate(P):
        for changes,unchanged in ((high,low),(low,high)):
            r=changes[0]+64*changes[1]
            for (q,h),v in t.get(r,{}).items():
                a,c=q%64,q>>6
                if a.bit_count()==c.bit_count()==unchanged[0].bit_count():
                    yield i,IDX[tuple(sorted((a,c,*unchanged)))],v,h

def action(M,spare=False):
    t=local(M,spare)
    it=spare_entries(t) if spare else active_entries(t)
    n=len(P) if spare else len(Q)
    # Two real output channels for a real source in the gauged basis.
    return sp(2*n,len(Q),((i+h*n,j,v) for i,j,v,h in it))

def compress(w):
    for k,a in w.items():
        assert all(np.array_equal(a,a.swapaxes(j,j+1)) for j in range(3))
    return np.array([w[occ(q)][tuple(S[occ(q)].index(v) for v in q)] for q in Q],dtype=np.int64)

seed=compress(b.w1)
assert sum(int(u)*int(v)**2 for u,v in zip(W,seed))==8072064
def kmap(x,a):
    t=defaultdict(dict)
    for k,states in enumerate(S):
        for r,row in enumerate(b.RR[x,a,k]):
            for q,v in row:
                t[states[r]][states[q],0]=v
    return sp(len(Q),len(Q),((i,j,v) for i,j,v,h in active_entries(t)))

K={(x,a):kmap(x,a) for x,a in product(range(3),repeat=2)}
def unitpow(x,a):
    return np.array([int(b.U[x,a,int(k)]==1) for k in KIND],dtype=np.int64)
def sign(x,a):
    return 1-2*unitpow(x,a)
def column(x,a,w):
    return apply(K[x,a],w)
def zact(x,w):
    return lin(*[(x[a],column(a,a,w)) for a in range(3)])

def h3inputs():
    # Rebuild the six u_cd by the formulas in tools/blocks.py, in sorted coordinates.
    # All linear combinations and sparse actions are bounded before int64 evaluation.
    def omega(c,w):
        return lin(*[(1,sign(c,a)*column(c,a,column(c,a,w))) for a in range(3)])
    out={}
    for c in range(3):
        O=omega(c,seed)
        gg=lin((-471360,seed),(15824,O),(-121,omega(c,O)))
        for d in range(3):
            if d==c: continue
            f=column(c,c,gg)
            z=column(c,d,gg)
            # rho from the phases of K(c,c), K(d,c), K(d,c).
            rho=sign(c,d)
            val=lin((1,column(c,c,column(c,c,f))),
                    (-1,sign(c,d)*column(c,d,column(c,d,f))),
                    (-1,rho*column(c,c,column(c,d,z))),
                    (-1,rho*column(c,d,column(c,c,z))))
            div=1344*3360
            assert not (val%div).any()
            out[c,d]=val//div
            assert size(out[c,d])<=60
    return out
UU=h3inputs()

def base_fields(x):
    s=sum(v*v for v in x)
    z=zact(x,seed)
    p=lin((40*s,z),(-1,zact(x,zact(x,z))))
    for d,c in combinations(range(3),2):
        assert np.array_equal(unitpow(d,c),unitpow(c,d))
        def t(u):return lin((x[d],column(d,c,u)),(-x[c],column(c,d,u)))
        p=lin((1,p),(-1,sign(d,c)*t(t(z))))
    h=lin(*[(x[c]*(10*x[d]**2-2*s-4*x[c]**2),w) for (c,d),w in UU.items()])
    return p,h

# Every mixed base is cubic. Use four-point centred differences exact on cubics.
def jets(x):
    value=base_fields(x)
    ds=[]
    for j in range(3):
        def at(t):
            return base_fields(tuple(v+t*(i==j) for i,v in enumerate(x)))
        diff=[]
        for a,b1,c,d in zip(at(-2),at(-1),at(1),at(2)):
            v=lin((1,a),(-8,b1),(8,c),(-1,d))
            assert not (v%12).any()
            diff.append(v//12)
        ds.append(diff)
    return {'S':(seed,[np.zeros_like(seed)]*3),
            'Phi':(value[0],[d[0] for d in ds]),'H3':(value[1],[d[1] for d in ds])}

rows=defaultdict(list)
for r in json.loads(b.m.pinned(b.R,'manifest'))['rows']:
    rows[f"{r['width']},{r['degree']}"].append(r)
keys=sorted({(r["seed"],r["power"]) for rs in rows.values() for r in rs})
assert len(keys)==12 and len(rows)==16
ix={k:i for i,k in enumerate(keys)}
def arrays(x):
    vals,grads={},{}
    for fam,(v,ds) in jets(x).items():
        for p in range(7):
            if (fam,p) in ix:
                vals[fam,p]=v
                grads[fam,p]=ds
            if p==max(k for f,k in keys if f==fam):break
            ds=[lin((1,zact(x,d)),(1,column(j,j,v))) for j,d in enumerate(ds)]
            v=zact(x,v)
    for k in keys:
        deg=k[1]+3*(k[0]!='S')
        assert np.array_equal(lin(*zip(x,grads[k])),lin((deg,vals[k])))
    return np.stack([vals[k] for k in keys],axis=1),[np.stack([grads[k][j] for k in keys],axis=1) for j in range(3)]

def factor(k,l):
    f,p=k
    g,q=l
    z={'S':F(1),'Phi':F(8),'H3':F(-416,55)}
    n=p+q-(f!='S')-(g!='S')
    assert n%2==0
    return z[f]*z[g]*F(2)**(n//2)/8072064
factors={(i,j):factor(k,l) for i,k in enumerate(keys) for j,l in enumerate(keys)
         if (k[1]+l[1]+(k[0]!='S')+(l[0]!='S'))%2==0}

def gram(A,B,weights):
    assert A.shape==B.shape and len(weights)==len(A)
    # 18-bit limbs. All matrix products are integer and bounded before summation.
    def limbs(a):
        while size(a)>=2**18:
            v=((a+2**17)%2**18)-2**17 if size(a)<2**62 else None
            assert v is not None
            yield v
            a=(a-v)//2**18
        yield a
    ans=np.zeros((len(keys),len(keys)),dtype=object)
    aa,bb=list(limbs(A)),list(limbs(B))
    for i,u in enumerate(aa):
        for j,v in enumerate(bb):
            assert size(u)*size(v)*int(weights.sum())<2**63
            ans+=np.einsum('ki,kj->ij',u*weights[:,None],v,optimize=False).astype(object)*(1<<(18*(i+j)))
    return ans

def operators():
    mats={}
    for j in range(3):
        for i in (*AX,1):
            for a in range(3):
                if i==AX[a] and a==j:continue
                mats['B',i,j,a]=action(B(i,j,a),i==1)
        mats['R',1,AX[j]]=action(R(1,AX[j]),True)
    for d,c in combinations(range(3),2):
        mats['R',AX[d],AX[c]]=action(R(AX[d],AX[c]))
        mats['C',c,d]=action(C(c,d))
    return mats

def point(x,mats,split=False,selected=None):
    A,ds=arrays(x)
    n=len(Q)
    def act(*k):return apply(mats[k],A)
    def BA(i,c):return lin(*[(x[a],act('B',i,c,a)) for a in range(3) if ('B',i,c,a) in mats])
    tau,beta=defaultdict(F),defaultdict(F)
    def add(dest,mat,scale=F(1)):
        for (i,j),f in factors.items():
            dest[keys[i],keys[j]]+=scale*int(mat[i,j])*f
        return dest
    mass=add(defaultdict(F),gram(A,A,W))
    rg,bg=[],[]
    for a,i in enumerate(AX):
        rg.append(add(defaultdict(F),gram(A,ds[a],W)))
        add(tau,gram(ds[a],ds[a],W))
        radial=BA(i,a)
        assert not radial[n:].any()
        bg.append(add(defaultdict(F),gram(radial[:n],A,W),F(-1,2)))
        add(beta,gram(radial[:n],ds[a],W),F(-1,2))
        r=act('R',1,i)
        u=BA(1,a)
        ws=np.tile(WP,2)
        if split:
            # Deliberately remove cross-occupation interference.
            odd=(KIND%2)[:,None]
            r0=apply(mats['R',1,i],A*odd)
            u0=lin(*[(x[j],apply(mats['B',1,a,j],A*odd)) for j in range(3)])
            rs=[(r0,u0),(lin((1,r),(-1,r0)),lin((1,u),(-1,u0)))]
        else:rs=[(r,u)]
        for r1,u1 in rs:
            add(tau,gram(r1,r1,ws),F(6,16*x[a]**2))
            add(beta,gram(u1,r1,ws),F(-6,8*x[a]))
    for d,c in combinations(range(3),2):
        i,j=AX[d],AX[c]
        den=4*(x[c]**2-x[d]**2)
        r=act('R',i,j)
        q=act('C',c,d)
        for a,h,e in [(c,d,(i,c)),(d,c,(j,d))]:
            u=lin((x[a],r),(-2*x[h],q))
            wa=np.tile(W,2)
            add(tau,gram(u,u,wa),F(1,den**2))
            add(beta,gram(BA(*e),u,wa),F(-1,2*den))
    g=b.m.invariants(x)
    def pieces(row):
        e=row['exponents']
        w=int(row['coefficient'])
        def der(j):
            dg=[2*x[j],2*x[j]*sum(a*a for i,a in enumerate(x) if i!=j),
                2*x[j]*prod(a*a for i,a in enumerate(x) if i!=j)]
            return w*sum(e[h]*dg[h]*prod(g[i]**(v-(h==i)) for i,v in enumerate(e)) for h in range(3) if e[h])
        return (row['seed'],row['power']),w*prod(a**v for a,v in zip(g,e)),[der(j) for j in range(3)]
    parts={l:list(map(pieces,rs)) for l,rs in rows.items()}
    vals={}
    for l,r in product(rows,repeat=2):
        if selected is not None and (l,r) not in selected:continue
        t=h=F(0)
        if (int(l[-1])+int(r[-1]))%2==0:
            for (k,a,da),(q,c,dc) in product(parts[l],parts[r]):
                t+=a*c*tau[k,q]
                h+=a*c*beta[k,q]
                for j in range(3):
                    t+=da[j]*dc[j]*mass[k,q]+da[j]*c*rg[j][k,q]+a*dc[j]*rg[j][q,k]
                    h+=a*dc[j]*bg[j][k,q]
        vals['tau',l,r]=t
        vals['beta',l,r]=h
    if selected is not None:return vals
    for l,r in product(rows,repeat=2):
        assert vals['tau',l,r]==vals['tau',r,l]
    return vals

def reference():
    j=json.loads(pinned(ZDIR/'triangle-derivatives-20261230/angular_full.json',
        '509ed28b0660f3ecaed57699af820e5947f8bd3455721dd8b493f95dae4bd6ff'))
    return {(r['family'],*r['pair']):(r['degree'],{tuple(map(int,e.split(','))):F(v)
            for e,v in r['coefficients'].items()}) for r in j['records']}

FIT=('123','124','134','234','125','135','235','126','245','136')
HOLD=('146','237')  # different from the earlier angular fixtures
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--selected',action='store_true',help='emit 50 input polynomials without reading the angular archive')
    reduced=parser.parse_args().selected
    selected=None
    if reduced:
        from reduce_pairs import slots
        selected=set(slots['beta'])|set(slots['tau'])
    mats=operators()
    print('local maps ready',file=sys.stderr,flush=True)
    xs=[tuple(map(int,s)) for s in FIT+HOLD]
    results=[]
    for x in xs:
        results.append(point(x,mats,selected=selected))
        print('evaluated',x,file=sys.stderr,flush=True)
    if reduced:
        out=[]
        for f in ('tau','beta'):
            for l,r in slots[f]:
                deg=int(l[-1])+int(r[-1])-(2 if f=='tau' else 0)
                ys=[v[f,l,r] for v in results]
                poly=b.m.interpolate(xs[:len(FIT)],ys[:len(FIT)],deg//2)
                assert all(y==b.m.evaluate(poly,x) for x,y in zip(xs,ys))
                out.append(dict(family=f,pair=[l,r],coefficients={','.join(map(str,e)):str(c) for e,c in poly.items() if c}))
        print(json.dumps(dict(records=out),indent=2))
        return
    control=point(xs[0],mats,split=True)
    # The only use of the earlier angular answer is below this line.
    ref=reference()
    counts=Counter()
    ncoeff=Counter()
    bad=Counter()
    same=Counter()
    for k,(d,p) in ref.items():
        family,l,r=k
        assert d==int(l[-1])+int(r[-1])-(2 if family=='tau' else 0)
        ys=[v[k] for v in results]
        if d%2:
            assert not any(ys)
            poly={}
        else:
            poly={e:c for e,c in b.m.interpolate(xs[:len(FIT)],ys[:len(FIT)],d//2).items() if c}
        assert all(y==b.m.evaluate(poly,x) for x,y in zip(xs,ys)), k
        assert poly==p,k
        counts[family]+=1
        ncoeff[family]+=len(poly)
        if d%2==0:
            same[family]+=1
            if control[k]!=ys[0]:
                bad[family]+=1
    assert counts=={'tau':136,'beta':256} and ncoeff=={'tau':265,'beta':616}
    assert bad['tau']>0 and bad['beta']>0
    print(json.dumps(dict(fit=FIT,excluded=HOLD,block_states=list(map(len,S)),
      symmetric_by_k=[int((KIND==k).sum()) for k in range(7)],
      symmetric_coordinates=len(Q),expanded_equal_occupancy=int(W.sum()),
      spare_by_k=[sum(occ(l)==k for h,l in P) for k in range(6)],
      spare_coordinates=len(P),expanded_spare=int(WP.sum()),
      active_maps=sum(M.shape[0]==2*len(Q) for M in mats.values()),
      spare_maps=sum(M.shape[0]==2*len(P) for M in mats.values()),
      max_local_row_l1=max(M.bound for M in mats.values()),
      records_compared=counts,nonzero_coefficients=ncoeff,
      parity_allowed_records=same,omit_interference_mismatches_at_123=bad),indent=2))
if __name__=='__main__':main()
