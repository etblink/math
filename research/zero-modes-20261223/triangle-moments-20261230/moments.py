"""Exact native-packed diagonal pure-Y moments via eight disjoint mode triangles.

Inputs pinned by Git blob; no adapted mode data or frozen coefficients used
until final comparisons. NumPy integer operations only; norms and interpolation
are Python integers/Fractions. Requires Python 3.10+, NumPy >=2.0.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
import hashlib
from itertools import combinations, product
import json
from math import comb, prod
from pathlib import Path
import re
import numpy as np

BASE="research/computational/python-first-20261124/bfss-physical-implication/"
PREFIX="lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/"
INPUTS={
 "gamma":(PREFIX+"BFSSMSYPythonGammaRows.lean","818ff344566c2f2552a30591d92fb7f718efe866"),
 "seed":(PREFIX+"BFSSFixed52SeedData.lean","ea83d318f36e1a2f169169dffc7b5a6efcebda46"),
 "manifest":(BASE+"LITERAL_FIXED52_TRIAL_001.json","1737fd8df46d561530ccc7b8cd3d7f3bc223148d"),
 "records":(BASE+"local-exact/reconstruction_13fit_2hold.json","aef623abeed41d60c3c5ce1462c26a4582364964")}
# diagonal x_{8,0}=a, x_{7,1}=b, x_{0,2}=c.
AXES=((8,0),(7,1),(0,2))
FIT=((0,0,1),(0,1,1),(1,1,1),(0,1,2),(1,1,2),(0,1,3),(1,2,2))
HOLD=((1,1,3),(1,2,3))
ANCHOR=(1,0,0)

def pinned(root,key):
    path,sha=INPUTS[key]; raw=(root/path).read_bytes()
    assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==sha
    return raw.decode()

def tables(txt,name):
    vals=re.findall(r'\|\s*(\d+)\s*=>\s*!\[([^\]]+)\]',txt.split('private def '+name,1)[1])[:9]
    assert [int(i) for i,_ in vals]==list(range(9))
    return [[int(x) for x in re.findall(r'-?\d+',row)] for _,row in vals]

def decode(txt):
    blocks=re.findall(r'"([0-9a-f]*)"',txt.split('def seedBlocks')[1])
    assert len(blocks)==256
    out={}
    for b,w in enumerate(blocks):
        assert len(w)%6==0
        last=-1
        for t in range(0,len(w),6):
            j,c=int(w[t:t+4],16),int(w[t+4:t+6],16)-128
            assert j>last and c
            last=j
            out[(b<<16)+j]=c
    assert len(out)==19136 and sum(c*c for c in out.values())==8072064
    return out

def term(perm,sign,i,a,s):
    # normalized Majoranas acting right-to-left on input mask m. The phase i
    # is from K, and the factor sqrt(2) for each theta is in packedAction.
    t=perm[i][s]; u=3*(s//2)+(a+1)%3; v=3*(t//2)+(a+2)%3
    k,l=s%2,t%2
    par=((1<<(v+l))-1)^((1<<(u+k))-1)
    flip=(1<<u)^(1<<v)
    c=sign[i][s]*(-1 if v<u+k else 1)
    return u,v,flip,par,c,(1+k+l)%4

def scalar_amp(T,m):
    _,_,_,p,c,phase=T
    return c*(-1 if (m&p).bit_count()%2 else 1)*(1,1j,-1,-1j)[phase]

def make_graph(perm,sign):
    edges=[]
    for axis,(i,a) in enumerate(AXES):
        for s in range(0,16,2):
            T,U=term(perm,sign,i,a,s),term(perm,sign,i,a,s+1)
            assert T[:3]==U[:3]
            u,v=T[:2]
            assert u!=v and T[3]^U[3]==(1<<u)^(1<<v)
            assert (T[5]-U[5])%2==0
            for b,c in product(range(2),repeat=2):
                m=(b<<u)|(c<<v)
                amp=scalar_amp(T,m)+scalar_amp(U,m)
                assert (amp==0)==(b==c) and abs(amp) in (0,2)
            edges.append((axis,u,v,T,U))
    graph=defaultdict(set)
    for _,u,v,*_ in edges:
        graph[u].add(v);graph[v].add(u)
    groups=[]
    while graph:
        a=min(graph); g=sorted({a}|graph[a]); assert len(g)==3
        for b in g:
            assert graph[b]==set(g)-{b}
            del graph[b]
        groups.append(g)
    assert len(groups)==8
    return edges,groups

def active_masks(seed,groups):
    gm=[sum(1<<j for j in g) for g in groups]
    sectors=Counter(tuple((m&q).bit_count() for q in gm) for m in seed)
    local=[[ [sum(1<<j for j in sub) for sub in combinations(g,k)] for k in range(4)] for g in groups]
    masks=[sum(q) for occ in sectors for q in product(*(local[j][k] for j,k in enumerate(occ)))]
    assert len(masks)==len(set(masks))==132002
    assert set(seed)<=set(masks)
    dims=Counter(prod(comb(3,k) for k in occ) for occ in sectors)
    assert len(sectors)==226 and sum(d*n for d,n in dims.items())==len(masks)
    return np.array(sorted(masks),dtype=np.int64),sectors,dims

def build_ops(masks,edges):
    ops=[]
    for axis,u,v,T,U in edges:
        src=np.flatnonzero(((masks>>u)^(masks>>v))&1)
        m=masks[src]
        out=m^T[2]
        dst=np.searchsorted(masks,out)
        assert np.array_equal(masks[dst],out)
        sg=np.where(np.bitwise_count(m & T[3])%2, -2*T[4],2*T[4]).astype(np.int64)
        # On unequal occupations T and U amplitudes coincide; phase included below.
        for i in (0,len(src)//2,len(src)-1):
            assert scalar_amp(T,int(m[i]))+scalar_amp(U,int(m[i]))==int(sg[i])*(1,1j,-1,-1j)[T[5]]
        ops.append((axis,src,dst,sg,T[5]))
    return ops

def add(dst_r,dst_i,dst,r,i,sg,phase):
    if phase==0: dst_r[dst]+=sg*r;dst_i[dst]+=sg*i
    elif phase==1: dst_r[dst]-=sg*i;dst_i[dst]+=sg*r
    elif phase==2: dst_r[dst]-=sg*r;dst_i[dst]-=sg*i
    else: dst_r[dst]+=sg*i;dst_i[dst]-=sg*r

def step(r,i,x,ops):
    a,b=np.zeros_like(r),np.zeros_like(i)
    # l1 (real+imaginary) component bound before all int64 additions
    bound=(int(abs(r).max())+int(abs(i).max()))*16*sum(abs(t) for t in x)
    assert bound<2**63
    for axis,src,dst,sg,phase in ops:
        if x[axis]: add(a,b,dst,r[src],i[src],sg*x[axis],phase)
    return a,b

def reference_seed(seed,perm,sign,x):
    # Unpaired 48-term direct literal action, kept separate from graph action.
    out=defaultdict(lambda:[0,0])
    for m,c in seed.items():
        for axis,(i,a) in enumerate(AXES):
            if not x[axis]: continue
            for s in range(16):
                T=term(perm,sign,i,a,s)
                z=c*x[axis]*scalar_amp(T,m)
                q=out[m^T[2]];q[0]+=int(z.real);q[1]+=int(z.imag)
    return {m:tuple(v) for m,v in out.items() if any(v)}

def normsq(r,i):
    return sum(int(a)**2+int(b)**2 for a,b in zip(r,i))

def monomials(k):
    return [(k-2*b-3*c,b,c) for c in range(k//3+1) for b in range((k-3*c)//2+1)]
def invariants(x):
    a,b,c=(n*n for n in x)
    return a+b+c,a*b+a*c+b*c,a*b*c
def row(x,k):
    return [prod(a**b for a,b in zip(invariants(x),p)) for p in monomials(k)]
def interpolate(xs,ys,k):
    m=[list(map(F,row(x,k)))+[F(y)] for x,y in zip(xs,ys)]
    n=len(monomials(k));p=0
    for j in range(n):
        a=next(i for i in range(p,len(m)) if m[i][j])
        m[p],m[a]=m[a],m[p]
        d=m[p][j];m[p]=[x/d for x in m[p]]
        for i in range(len(m)):
            if i!=p:
                d=m[i][j]
                m[i]=[v-d*w for v,w in zip(m[i],m[p])]
        p+=1
    assert all(all(v==0 for v in r) for r in m[n:])
    return dict(zip(monomials(k),[r[-1] for r in m[:n]]))
def evaluate(poly,x):
    return sum(c*prod(t**n for t,n in zip(invariants(x),e)) for e,c in poly.items())

def main():
    p=argparse.ArgumentParser();p.add_argument("--root",type=Path,default=Path("."));args=p.parse_args()
    gt=pinned(args.root,"gamma");perm=tables(gt,"sourcePerm");sign=tables(gt,"sourceSign")
    seed=decode(pinned(args.root,"seed")); edges,groups=make_graph(perm,sign)
    masks,sectors,dims=active_masks(seed,groups)
    ops=build_ops(masks,edges)
    initial=np.zeros(len(masks),dtype=np.int64)
    ii=np.searchsorted(masks,np.array(list(seed),dtype=np.int64));initial[ii]=list(seed.values())
    assert normsq(initial,np.zeros_like(initial))==8072064
    fixture_receipts={}
    for x in (*FIT,*HOLD,ANCHOR):
        r,i=initial.copy(),np.zeros_like(initial)
        results=[]
        for k in range(1,7):
            r,i=step(r,i,x,ops)
            if k==1 and x in ((1,1,1),(1,2,3),ANCHOR):
                ref=reference_seed(seed,perm,sign,x)
                actual={int(m):(int(a),int(b)) for m,a,b in zip(masks,r,i) if a or b}
                assert ref==actual
            count=int(np.count_nonzero((r!=0)|(i!=0)))
            norm=normsq(r,i)
            results.append({"p":k,"support":count,"K_power_norm_sq":str(norm),"Y_even_moment":str(F(norm,2**k*8072064))})
        fixture_receipts[",".join(map(str,x))]=results
    def normval(x,k):return F(fixture_receipts[",".join(map(str,x))][k-1]["Y_even_moment"])
    polys={}
    for k in range(1,7):
        pol=interpolate(FIT,[normval(x,k) for x in FIT],k)
        assert all(evaluate(pol,x)==normval(x,k) for x in (*FIT,*HOLD,ANCHOR))
        polys[2*k]=pol
    assert polys[2]=={(1,0,0):F(80,3)}
    assert polys[4]=={(2,0,0):F(48512,33),(0,1,0):F(14568,11)}
    assert normval(ANCHOR,3)==F(297640960,3003)
    assert fixture_receipts["1,0,0"][0]["K_power_norm_sq"]=="430510080"
    assert fixture_receipts["1,0,0"][1]["K_power_norm_sq"]=="47465693184"
    # Negative control: drop a triangle edge sign. Not the same graph moment.
    bad=list(ops);a,s,d,z,h=bad[0];bad[0]=(a,s,d,-z,h)
    good=step(initial,np.zeros_like(initial),(1,1,1),ops)
    wrong=step(initial,np.zeros_like(initial),(1,1,1),bad)
    assert not all(np.array_equal(a,b) for a,b in zip(good,wrong))
    # Read the archived records only now, for comparison with global polynomial predictions.
    rows=defaultdict(list)
    for r in json.loads(pinned(args.root,"manifest"))["rows"]:
        rows[f"{r['width']},{r['degree']}"].append(r)
    pure={l for l,rs in rows.items() if all(r["seed"]=="S" for r in rs)}
    assert len(pure)==10
    rec=json.loads(pinned(args.root,"records"))["records"]
    # Archive-only parity counts; these are not native identities.
    parity_counts={}
    for fam,records in rec.items():
        count=0
        for r in records:
            d1,d2=(int(l.split(",")[1]) for l in r["pair"])
            if (d1+d2+(1 if fam in ("y","v") else 0))%2:
                assert not r.get("coefficients"),(fam,r)
                count+=1 if len(records)==256 or r["pair"][0]==r["pair"][1] else 2
        assert count==128
        parity_counts[fam]=count
    checks=[]
    for fam,extra in (("mass",0),("y",1)):
        for record in rec[fam]:
            l,q=record["pair"]
            if l not in pure or q not in pure:continue
            poly=defaultdict(F)
            for a,b in product(rows[l],rows[q]):
                n=a["power"]+b["power"]+extra
                if n%2: continue
                for e,c in polys[n].items():
                    ee=tuple(x+y+z for x,y,z in zip(e,a["exponents"],b["exponents"]))
                    poly[ee]+=int(a["coefficient"])*int(b["coefficient"])*c
            actual={e:c for e,c in poly.items() if c}
            expected={tuple(r["exponents"]):F(r["coefficient"]) for r in record.get("coefficients",[])}
            assert actual==expected,(fam,l,q,actual,expected)
            checks.append({"family":fam,"pair":record["pair"],"degree":record["degree"],"nonzero_coefficients":len(actual)})
    assert Counter(r["family"] for r in checks)=={"mass":55,"y":55}
    print(json.dumps({"input_git_blobs":{v[0]:v[1] for v in INPUTS.values()},
        "axes":AXES,"triangles":groups,"seed_support":len(seed),"seed_sector_count":len(sectors),
        "sector_dimensions":{"%d"%k:v for k,v in sorted(dims.items())},"active_union_size":len(masks),
        "fit":FIT,"holdout":HOLD,"fixture_results":fixture_receipts,
        "moments":{str(k):{",".join(map(str,e)):str(c) for e,c in v.items()} for k,v in polys.items()},
        "unpaired_seed_controls":3,"reversed_edge_detected":True,
        "record_counts":dict(Counter(r["family"] for r in checks)),"record_coefficients":sum(r["nonzero_coefficients"] for r in checks),
        "archive_only_ordered_parity_zeros":parity_counts,
        "checks":checks},indent=2))

if __name__=="__main__":main()
