"""Independent tensor-sector evaluation of native diagonal K even moments.

Rebuild the local phase gauges from the literal input, transform the original
integer occupation seed (including the fermionic reordering sign), compare
sector vectors with an optional factor permutation, and evaluate only distinct
rescaled real representatives. Uses moments.py as the common pinned source
decoder and literal two-Majorana coefficient rule, but not its power evaluator.
"""
import argparse
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import gcd
import json
from pathlib import Path
import numpy as np
from moments import (pinned,tables,decode,make_graph,scalar_amp,FIT,HOLD,ANCHOR)

UNITS=(1,1j,-1,-1j)

def phase_of(z):
    # z is one of the four exact signed units (or their doubles).
    assert z in UNITS
    return UNITS.index(z)

def reorder_check(groups,edges):
    # Boolean polarization of the inversion-count quadratic form P:
    # P(m xor f)+P(m) = P(f)+linear_f(m) modulo 2.
    # The phase corrects every packed hopping mask, not just the seed.
    order=[v for g in groups for v in g]
    inv=[(a,b) for a,b in combinations(range(24),2) if order.index(a)>order.index(b)]
    detected=0
    for _,u,v,T,U in edges:
        group=next(g for g in groups if u in g)
        assert v in group
        gm=sum(1<<j for j in group)
        f=(1<<u)^(1<<v)
        const=sum(((f>>a)&(f>>b)&1) for a,b in inv)%2
        linear=0
        for a,b in inv:
            if f>>b&1:linear^=1<<a
            if f>>a&1:linear^=1<<b
        assert const==0 and linear&gm==0
        for Q in (T,U):
            assert (Q[3]^linear)&~gm==0
        detected+=bool(linear)
    assert detected>0
    return detected

def local_forms(groups,edges):
    forms={}
    for j,g in enumerate(groups):
        ed=sorted(e for e in edges if e[1] in g)
        vs=[next(v for v in g if v not in e[1:3]) for e in ed]
        for k in (1,2):
            masks=[(1<<v) if k==1 else sum(1<<b for b in g)^(1<<v) for v in vs]
            # For each axis, H entry is a signed unit times 2. Local other
            # triangle occupations are zero; the reordering sign is applied later.
            entries={}
            for axis,u,v,T,U in ed:
                for q,m in enumerate(masks):
                    out=m^T[2]
                    if out in masks:
                        r=masks.index(out)
                        z=scalar_amp(T,m)+scalar_amp(U,m)
                        assert abs(z)==2
                        entries[axis,r,q]=phase_of(z/2)
            assert len(entries)==6
            ph=[0,(-entries[2,1,0])%4,(-entries[1,2,0])%4]
            flux=1 if k==1 else -1
            # Check local gauge gives H_plus (one occupied) or H_minus (two occupied).
            for (a,r,q),e in entries.items():
                assert (ph[r]+e-ph[q])%4==(2 if k==2 and a==0 else 0)
            # Gauge H_minus to -H_plus by diag(1,-1,-1).
            if k==2:ph=[(x+(2 if v else 0))%4 for v,x in enumerate(ph)]
            for (a,r,q),e in entries.items():
                assert (ph[r]+e-ph[q])%4==(0 if k==1 else 2)
            forms[j,k]=(vs,ph,flux)
    return forms

def sectors_from_seed(seed,groups,forms):
    order=[v for g in groups for v in g]
    inv=[(a,b) for a,b in combinations(range(24),2) if order.index(a)>order.index(b)]
    gm=[sum(1<<j for j in g) for g in groups]
    sector={}
    for m,c in seed.items():
        occ=tuple((m&q).bit_count() for q in gm)
        minus=sum(k==2 for k in occ);plus=sum(k==1 for k in occ)
        active=sorted((j for j,k in enumerate(occ) if k in (1,2)),key=lambda j:(forms[j,occ[j]][2],j))
        op_sign=1
        if minus>plus:
            active=active[minus:]+active[:minus]
            minus,plus=plus,minus;op_sign=-1
        labels=[];ph=2*sum(((m>>a)&(m>>b)&1) for a,b in inv)
        for j in active:
            vs,ps,_=forms[j,occ[j]]
            lab=next(q for q,v in enumerate(vs) if ((m>>v)&1)==(occ[j]==1))
            labels.append(lab);ph+=ps[lab]
        vec=sector.setdefault(occ,{"type":(minus,plus),"active_order":active,"operator_sign":op_sign,"values":{}})
        assert tuple(labels) not in vec["values"]
        vec["values"][tuple(labels)]=(c,ph%4)
    return sector

def group_sectors(sector):
    reps=defaultdict(list); membership=[]
    for occ,info in sorted(sector.items()):
        minus,plus=info["type"];n=minus+plus
        # All transformed coefficients have common real/imaginary phase.
        parity={p%2 for _,p in info["values"].values()}
        assert len(parity)==1
        iota=parity.pop()
        v={k:c*(-1 if (p-iota)%4==2 else 1) for k,(c,p) in info["values"].items()}
        g=gcd(*v.values());assert g>0
        A=np.zeros((3,)*n,dtype=np.int64)
        phase=1 if v[min(v)]>0 else -1
        for k,c in v.items():A[k]=phase*c//g
        matched=None
        for k,(R,_) in enumerate(reps[minus,plus]):
            for p,q in product(permutations(range(minus)),permutations(range(minus,n))):
                Ap=A.transpose(p+q)
                if np.array_equal(Ap,R):
                    matched=(k,p+q,1);break
                if np.array_equal(Ap,-R):
                    matched=(k,p+q,-1);break
            if matched is not None:break
        if matched is None:
            matched=(len(reps[minus,plus]),tuple(range(n)),1)
            reps[minus,plus].append((A,0))
        k,perm,sg=matched
        R,weight=reps[minus,plus][k]
        assert np.array_equal(A.transpose(perm),sg*R)
        reps[minus,plus][k]=(R,weight+g*g)
        membership.append({"occupations":occ,"type":[minus,plus],"representative":k,"active_order":info["active_order"],
          "overall_K_sign":info["operator_sign"],"phase_i_power":iota,"signed_scale":g*phase*sg,"factor_permutation":perm})
    return reps,membership

def normsq(A):return sum(int(a)**2 for a in A.flat)
def step(A,minus,x):
    n=A.ndim
    if n==0:return np.zeros_like(A)
    a,b,c=x;H=np.array([[0,2*c,2*b],[2*c,0,2*a],[2*b,2*a,0]],dtype=np.int64)
    assert int(abs(A).max())*n*2*sum(abs(t) for t in x)<2**63
    out=np.zeros_like(A)
    for j in range(n):
        v=np.moveaxis(A,j,0)
        res=(H@v.reshape(3,-1)).reshape(v.shape)
        if j<minus:out-=np.moveaxis(res,0,j)
        else:out+=np.moveaxis(res,0,j)
    return out

def main():
    p=argparse.ArgumentParser();p.add_argument("--root",type=Path,default=Path("."));p.add_argument("--raw-receipt",type=Path,required=True);args=p.parse_args()
    gamma=pinned(args.root,"gamma");perm=tables(gamma,"sourcePerm");sign=tables(gamma,"sourceSign")
    seed=decode(pinned(args.root,"seed"))
    edges,groups=make_graph(perm,sign);detected=reorder_check(groups,edges);forms=local_forms(groups,edges)
    sector=sectors_from_seed(seed,groups,forms)
    reps,membership=group_sectors(sector)
    dim=sum(A.size for rs in reps.values() for A,_ in rs)
    norm=sum(weight*normsq(A) for rs in reps.values() for A,weight in rs)
    assert len(sector)==226 and sum(map(len,reps.values()))==18 and dim==23266 and norm==8072064
    raw=json.loads(args.raw_receipt.read_text())
    checked=0
    for x in (*FIT,*HOLD,ANCHOR):
        expected=raw["fixture_results"][",".join(map(str,x))]
        totals=[0]*6
        for (minus,plus),rs in reps.items():
            for A,weight in rs:
                w=A
                for p in range(6):
                    w=step(w,minus,x)
                    totals[p]+=weight*normsq(w)
        assert totals==[int(r["K_power_norm_sq"]) for r in expected]
        checked+=len(totals)
    # The explicit representatives are sparse ternary arrays; keep the entire
    # mapping (including phase and signed scale) for a small native binding.
    cert=[]
    for (minus,plus),rs in sorted(reps.items()):
        for j,(A,w) in enumerate(rs):
            cert.append({"type":[minus,plus],"id":j,"weight":w,"dimension":A.size,
                         "nonzero":[[i,int(c)] for i,c in enumerate(A.flat) if c]})
    print(json.dumps({"sector_count":len(sector),"representative_count":len(cert),"representative_dimension_sum":dim,
        "seed_norm_sq":norm,"raw_coordinate_even_moments_matched":checked,
        "reordering_edges_checked":len(edges),"omitting_reorder_detected":detected,
        "representative_support_sum":sum(len(r["nonzero"]) for r in cert),
        "local_phase_forms":[{"triangle":j,"occupation":k,"vertices_by_opposite_axis":v,"gauge_i_powers":p,"operator_sign":s}
                             for (j,k),(v,p,s) in sorted(forms.items())],
        "representatives":cert,"sector_membership":membership},separators=(",",":")))

if __name__=="__main__":main()
