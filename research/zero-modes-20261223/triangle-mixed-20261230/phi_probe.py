"""Exact four-component diagonal Phi pilot. Uses prior pinned literal decoder."""
import argparse, sys, json, hashlib
from pathlib import Path
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb, prod, gcd
from fractions import Fraction as F
import numpy as np

P=argparse.ArgumentParser()
P.add_argument('--root',type=Path,default=Path('.'))
P.add_argument('--save-coefficients',type=Path)
args=P.parse_args()
sys.path.insert(0,str(args.root/'research/zero-modes-20261223/triangle-moments-20261230'))
import moments as m

def main():
    p=m.tables(m.pinned(args.root,'gamma'),'sourcePerm');s=m.tables(m.pinned(args.root,'gamma'),'sourceSign')
    source=args.root/m.PREFIX/"BFSSFixed52PolynomialCores.lean"
    raw_source=source.read_bytes()
    assert hashlib.sha1(b"blob "+str(len(raw_source)).encode()+b"\0"+raw_source).hexdigest()=="13807f90e711af6b2d9d807bc3abab3d2ece7f3b"
    seed=m.decode(m.pinned(args.root,'seed'))
    axes=(8,7,0);edges={};graph=defaultdict(set)
    for i,a in product(axes,range(3)):
        ed=[]
        for j in range(0,16,2):
            T,U=m.term(p,s,i,a,j),m.term(p,s,i,a,j+1)
            assert T[:3]==U[:3] and T[3]^U[3]==T[2]
            u,v=T[:2];assert u!=v
            for b,c in product(range(2),repeat=2):
                mask=b<<u|c<<v;z=m.scalar_amp(T,mask)+m.scalar_amp(U,mask)
                assert (z==0)==(b==c) and abs(z) in (0,2)
            graph[u].add(v);graph[v].add(u);ed.append((a,u,v,T,U))
        edges[i,a]=ed
    groups=[]
    while graph:
        todo=[min(graph)];g=set()
        while todo:
            v=todo.pop()
            if v not in g:g.add(v);todo.extend(graph[v])
        groups.append(sorted(g))
        for v in g:del graph[v]
    assert groups==[[0,1,2,12,13,14],[3,4,5,15,16,17],[6,7,8,18,19,20],[9,10,11,21,22,23]]
    all_edges={tuple(sorted((u,v))) for E in edges.values() for _,u,v,_,_ in E}
    for g in groups:
        observed={e for e in all_edges if e[0] in g}
        assert observed=={(u,v) for u,v in combinations(g,2) if u%3!=v%3}
        assert len(observed)==12
    gm=[sum(1<<j for j in g) for g in groups]
    sectors=Counter(tuple((q&m0).bit_count() for q in gm) for m0 in seed)
    assert set(sectors)=={(k,)*4 for k in range(7)}
    loc=[[[sum(1<<i for i in p) for p in combinations(g,k)] for k in range(7)] for g in groups]
    masks=np.array(sorted(sum(q) for occ in sectors for q in product(*(loc[j][k] for j,k in enumerate(occ)))),dtype=np.int64)
    assert len(masks)==263844
    r=np.zeros(len(masks),dtype=np.int64)
    r[np.searchsorted(masks,np.array(list(seed),dtype=np.int64))]=list(seed.values())
    seedv=(r,np.zeros_like(r))
    ops={k:m.build_ops(masks,v) for k,v in edges.items()}

    def op(v,terms):
        r,i=v;out=(np.zeros_like(r),np.zeros_like(i))
        assert (int(abs(r).max())+int(abs(i).max()))*16*sum(abs(q) for q,_,_ in terms)<2**63
        for q,j,a in terms:
            if q:
                for _,src,dst,sg,phase in ops[j,a]:
                    m.add(*out,dst,r[src],i[src],q*sg,phase)
        return out

    def norm(v):return m.normsq(*v)
    def supp(v):return int(np.count_nonzero((v[0]!=0)|(v[1]!=0)))
    def add(*vs):
        b=sum(int(abs(w[0]).max())+int(abs(w[1]).max()) for w in vs)
        assert b<2**63
        return tuple(sum(w[i] for w in vs) for i in range(2))
    def scale(c,v):
        assert abs(c)*(int(abs(v[0]).max())+int(abs(v[1]).max()))<2**63
        return tuple(c*a for a in v)
    def inner(v,w):
        # Python integers after per-coordinate int64 safety check
        assert (int(abs(v[0]).max())+int(abs(v[1]).max()))*(int(abs(w[0]).max())+int(abs(w[1]).max()))<2**63
        return sum(map(int,v[0]*w[0]+v[1]*w[1]))
    def equal(v,w):return all(np.array_equal(a,b) for a,b in zip(v,w))
    # Commutator via literal color generators C= i sum_s t_{s,a+1}t_{s,a+2}.
    cops={}
    ident=[list(range(16)) for _ in range(9)];ones=[[1]*16 for _ in range(9)]
    for a in range(3):
        ed=[]
        for j in range(0,16,2):
            T,U=m.term(ident,ones,0,a,j),m.term(ident,ones,0,a,j+1)
            assert T[:3]==U[:3]
            ed.append((a,*T[:2],T,U))
        cops[a]=m.build_ops(masks,ed)
    def C(a,v):
        out=(np.zeros_like(v[0]),np.zeros_like(v[1]))
        assert (int(abs(v[0]).max())+int(abs(v[1]).max()))*16<2**63
        for _,src,dst,sg,phase in cops[a]:m.add(*out,dst,v[0][src],v[1][src],sg,phase)
        return out
    assert all(norm(C(a,seedv))==0 for a in range(3))
    # The ten cubic coefficient vectors (no interpolation or numerical inference).
    _,old=m.make_graph(p,s)
    old_masks=[sum(1<<j for j in g) for g in old]
    old_occs={tuple((b&q).bit_count() for q in old_masks) for b in seed}
    old_inside=np.array([tuple((int(b)&q).bit_count() for q in old_masks) in old_occs for b in masks])
    assert np.count_nonzero(old_inside)==132002
    zterms=[(a,axes[a],a,1) for a in range(3)]
    def pol_apply(w,terms):
        out={}
        for e,v in w.items():
            for k,j,a,c in terms:
                f=tuple(t+(l==k) for l,t in enumerate(e))
                v1=op(v,[(c,j,a)])
                out[f]=add(out[f],v1) if f in out else v1
        return out
    z1p=pol_apply({(0,0,0):seedv},zterms)
    z3p=pol_apply(pol_apply(z1p,zterms),zterms)
    qp={e:scale(-1,v) for e,v in z3p.items()}
    for d,c in combinations(range(3),2):
        terms=[(d,axes[d],c,1),(c,axes[c],d,-1)]
        for e,v in pol_apply(pol_apply(z1p,terms),terms).items():qp[e]=add(qp[e],scale(-1,v))
    for e,v in z1p.items():
        for a in range(3):
            f=tuple(t+2*(k==a) for k,t in enumerate(e))
            qp[f]=add(qp[f],scale(160,v))
    coeff={}
    for e,v in sorted(qp.items()):
        outside=int(np.count_nonzero(((v[0]!=0)|(v[1]!=0))&~old_inside))
        coeff[','.join(map(str,e))]={"support":supp(v),"outside_triangle_union":outside,"norm_sq":str(norm(v))}
    print("cubic coefficients",coeff,file=sys.stderr)
    assert all(v["outside_triangle_union"]==0 for v in coeff.values())
    if args.save_coefficients:
        np.savez(args.save_coefficients,**{''.join(map(str,e)):np.stack([masks[(v[0]!=0)|(v[1]!=0)],v[0][(v[0]!=0)|(v[1]!=0)],v[1][(v[0]!=0)|(v[1]!=0)]]) for e,v in qp.items()})

    results={}
    for x in [(1,0,0),(0,1,1),(1,1,1),(1,2,3)]:
        z=[(x[a],axes[a],a) for a in range(3)]
        A=[[(x[d],axes[d],c),(-x[c],axes[c],d)] for d,c in combinations(range(3),2)]
        Z=lambda w:op(w,z)
        B=lambda w:add(*(op(op(w,a),a) for a in A))
        z1=Z(seedv);z2=Z(z1);z3=Z(z2)
        Bz=B(z1);Q=add(scale(160*sum(t*t for t in x),z1),scale(-1,z3),scale(-1,Bz))
        assert equal(Q,add(*(scale(prod(t**d for t,d in zip(x,e)),v) for e,v in qp.items())))
        # Compare each antisymmetric colour entry with the appropriately oriented commutator on Z seed.
        # C acts on K as 2i times the oriented color rotation; test sign not chosen a priori.
        cc=[]
        for aa,(d,c) in zip(A,combinations(range(3),2)):
            a=3-d-c
            w=op(z1,aa);j=add(C(a,Z(z1)),scale(-1,Z(C(a,z1))))
            iw=(-2*w[1],2*w[0])
            assert equal(j,iw) or equal(j,scale(-1,iw))
            cc.append(0 if not supp(w) else (1 if equal(j,iw) else -1))
        # Off-diagonal K's leak from the old eight-triangle sectors.
        _,old=m.make_graph(p,s)
        old_masks=[sum(1<<j for j in g) for g in old]
        old_occs={tuple((b&q).bit_count() for q in old_masks) for b in seed}
        outside=sum(1 for a,b,c in zip(masks,*Q) if (b or c) and tuple((int(a)&q).bit_count() for q in old_masks) not in old_occs)
        # Phi=Q/sqrt(2) applied to normalized seed.
        results[','.join(map(str,x))]={"Z_support":supp(z1),"BZ_support":supp(Bz),"Phi_numerator_support":supp(Q),"Phi_outside_original_triangle_union":outside,"Phi_norm_sq":str(F(norm(Q),2*8072064)),"Y_Phi_inner":str(F(inner(z1,Q),2*8072064)),"commutator_signs_on_Z_seed":cc}
        print(x,results[','.join(map(str,x))],file=sys.stderr)
    print(json.dumps({"four_groups":groups,"each_component_graph":"K_2,2,2 (octahedral graph)","distinct_edges":len(all_edges),"seed_support":len(seed),"occupation_sectors":[[list(k),v] for k,v in sorted(sectors.items())],"union_dimension":len(masks),"color_generators_kill_seed":True,"cubic_coefficients":coeff,"fixtures":results},indent=2))
if __name__=='__main__':main()
