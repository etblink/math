"""Bounded exact source H3 spatial-trace pilot, no full O5 contractions."""
import argparse, sys, json, hashlib
from pathlib import Path
from itertools import product, combinations
from collections import defaultdict
from fractions import Fraction as F
from math import prod
import numpy as np

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--root',type=Path,default=Path('.'));ap.add_argument('--save-coefficients',type=Path);args=ap.parse_args()
    sys.path.insert(0,str(args.root/'research/zero-modes-20261223/triangle-moments-20261230'))
    import moments as m
    p=m.tables(m.pinned(args.root,'gamma'),'sourcePerm');s=m.tables(m.pinned(args.root,'gamma'),'sourceSign')
    source=args.root/m.PREFIX/"BFSSFixed52PolynomialCores.lean"
    raw_source=source.read_bytes()
    assert hashlib.sha1(b"blob "+str(len(raw_source)).encode()+b"\0"+raw_source).hexdigest()=="13807f90e711af6b2d9d807bc3abab3d2ece7f3b"
    seed=m.decode(m.pinned(args.root,'seed'))
    itype=np.int64
    masks=np.array(sorted(seed),dtype=itype)
    raw=(masks,np.array([seed[int(q)] for q in masks],dtype=itype),np.zeros_like(masks))
    N=1<<24
    R=np.zeros(N,dtype=itype);I=np.zeros_like(R);Tch=np.zeros(N,dtype=bool)
    terms={}
    for i,a in product(range(9),range(3)):
        ts=[]
        for j in range(0,16,2):
            T,U=m.term(p,s,i,a,j),m.term(p,s,i,a,j+1)
            assert T[:3]==U[:3] and T[3]^U[3]==T[2]
            u,v=T[:2];assert u!=v
            amps=[m.scalar_amp(T,b<<u|c<<v)+m.scalar_amp(U,b<<u|c<<v) for b,c in product(range(2),repeat=2)]
            keep_equal=bool(amps[0])
            assert all((z!=0)==((b==c)==keep_equal) for z,(b,c) in zip(amps,product(range(2),repeat=2)))
            assert all(abs(z) in (0,2) for z in amps)
            ts.append((T,keep_equal))
        terms[i,a]=ts
    def take():
        ids=np.flatnonzero(Tch);r=R[ids];i=I[ids]
        R[ids]=0;I[ids]=0;Tch[ids]=False
        ok=(r!=0)|(i!=0)
        return ids[ok],r[ok],i[ok]
    def bound(v):return int(abs(v[1]).max())+int(abs(v[2]).max()) if len(v[0]) else 0
    def K(i,a,v):
        idx,r,im=v
        assert 16*bound(v)<2**63
        for (u,w,flip,par,c,phase),eq in terms[i,a]:
            keep=((((idx>>u)^(idx>>w))&1)==(0 if eq else 1))
            q=idx[keep];out=q^flip;sg=np.where(np.bitwise_count(q&par)%2,-2*c,2*c)
            m.add(R,I,out,r[keep],im[keep],sg,phase);Tch[out]=True
        return take()
    def lin(vs):
        vs=list(vs);assert sum(abs(c)*bound(v) for c,v in vs)<2**63
        for c,(idx,r,i) in vs:
            if c:R[idx]+=c*r;I[idx]+=c*i;Tch[idx]=True
        return take()
    def norm(v):return sum(int(a)**2+int(b)**2 for a,b in zip(v[1],v[2]))
    def equal(v,w):return all(np.array_equal(a,b) for a,b in zip(v,w))
    def inner(v,w):
        idx,i,j=np.intersect1d(v[0],w[0],assume_unique=True,return_indices=True)
        assert bound(v)*bound(w)<2**63
        return sum(map(int,v[1][i]*w[1][j]+v[2][i]*w[2][j]))
    # Twice the symmetric spatial trace J_ab, keeping everything integral.
    def J2(a,b,v):
        out=[]
        for i in range(9):
            if a==b:out.append((2,K(i,a,K(i,b,v))))
            else:out.extend(((1,K(i,a,K(i,b,v))),(1,K(i,b,K(i,a,v)))))
        return lin(out)
    axes=(8,7,0)
    # On the literal 48-dimensional Majorana index, double commutators.
    G=[]
    for i in range(9):
        a=np.zeros((16,16),dtype=itype);a[np.arange(16),p[i]]=s[i];G.append(a)
    E=[]
    for a in range(3):
        z=np.zeros((3,3),dtype=itype);z[(a+1)%3,(a+2)%3]=1;z[(a+2)%3,(a+1)%3]=-1;E.append(z)
    M={(i,a):np.kron(G[i],E[a]) for i,a in product(range(9),range(3))}
    def comm(a,b):return a@b-b@a
    def D(k,d,c):
        # D_abc = sum_i [K_ia,[K_ib,K_kc]], then sum over the three
        # placements of the color equal-pair d and singleton c.
        Dm=np.zeros((48,48),dtype=itype)
        for a,b,f in ((d,d,c),(d,c,d),(c,d,d)):
            for i in range(9):Dm-=4*comm(M[i,a],comm(M[i,b],M[k,f]))
        co={}
        for ij,L in M.items():
            v=int(np.sum(Dm*L));den=int(np.sum(L*L));assert v%den==0
            if v:co[ij]=v//den
        assert np.array_equal(sum((n*M[ij] for ij,n in co.items()),start=np.zeros_like(Dm)),Dm)
        return co
    # 2 J_ab on the seed, reused over all diagonal points.
    J={}
    for a,b in combinations(range(3),2):
        J[a,b]=J2(a,b,raw);J[b,a]=J[a,b]
    for a in range(3):J[a,a]=J2(a,a,raw)
    assert equal(lin([(1,J[a,a]) for a in range(3)]),lin([(2880,raw)]))
    print('J2 seed support', {str(k):len(v[0]) for k,v in J.items()},file=sys.stderr)
    # For each (d,c), create the contracted H3 spatial trace contribution:
    # A+C here uses J2, so 4 times the ordered sum = 3(A+C) - 2D.
    coeff={};Ds={};Aleft={}
    for d,c in product(range(3),repeat=2):
        k=axes[c]
        zc=K(k,c,raw);zd=K(k,d,raw)
        Aleft[d,c]=lin([(1,J2(d,d,zc)),(2,J2(d,c,zd))])
        ac=lin([(1,Aleft[d,c]),(1,K(k,c,J[d,d])),(2,K(k,d,J[d,c]))])
        co=D(k,d,c);assert co=={(k,c):128*(1+2*(d==c))};Ds[f'{d},{c}']={f'{i},{a}':q for (i,a),q in co.items()}
        dv=lin([(q,K(i,a,raw)) for (i,a),q in co.items()])
        coeff[d,c]=lin([(3,ac),(-2,dv)])
        print('H3 trace coefficient',d,c,len(coeff[d,c][0]),file=sys.stderr)
    # The direct ordered contraction at the anchor, independent of D/J:
    # Ttrace W = a_c*(10 a_d² - 2s - 4a_c²); permutations over each
    # placement of color singleton and each spatial trace placement.
    # Repeated label d=c must carry multiplicity three.
    def direct_anchor():
        vectors=[]
        for d in range(3):
            c=0;k=axes[c];w=10*(d==0)-6
            for a,b,f in ((d,d,c),(d,c,d),(c,d,d)):
                for i in range(9):
                    vectors.extend([(w,K(i,a,K(i,b,K(k,f,raw)))),(w,K(i,a,K(k,b,K(i,f,raw)))),(w,K(k,a,K(i,b,K(i,f,raw))))])
        return lin(vectors)
    for a,b in product(range(3),repeat=2):
        assert equal(J[a,b],lin([(960*(a==b),raw)]))
    # Invariant orientation: W color trace and spatial trace are symmetric;
    # direct check kept only at anchor to avoid repeating large work.
    _,old=m.make_graph(p,s);gm=[sum(1<<j for j in g) for g in old]
    occ={tuple((i&j).bit_count() for j in gm) for i in seed}
    def outside(v):return sum(tuple((int(i)&j).bit_count() for j in gm) not in occ for i in v[0])
    # Full cubic coefficient vectors of four times h3Contraction.
    hp={}
    for (d,c),v in coeff.items():
        for a in range(3):
            e=tuple(int(j==c)+2*int(j==a) for j in range(3))
            v1=lin([(10*(a==d)-2-4*(a==c),v)])
            hp[e]=lin([(1,hp[e]),(1,v1)]) if e in hp else v1
    hpc={','.join(map(str,e)):{"support":len(v[0]),"outside_triangle_union":outside(v),"norm_sq":str(norm(v))} for e,v in sorted(hp.items())}
    assert all(not outside(v) for v in hp.values())
    # Retain all sparse coefficient vectors for local exact relation search.
    if args.save_coefficients: np.savez(args.save_coefficients,**{''.join(map(str,e)):np.stack(v) for e,v in hp.items()})
    result={}
    for x in [(1,0,0),(0,1,1),(1,1,1),(1,2,3)]:
        ss=sum(t*t for t in x)
        w=lin([(x[c]*(10*x[d]**2-2*ss-4*x[c]**2),v) for (d,c),v in coeff.items()])
        assert equal(w,lin([(3*x[c]*(10*x[d]**2-2*ss-4*x[c]**2),v) for (d,c),v in Aleft.items()]))
        # w is four times unnormalized h3Contraction, so H3 = w/(2640 sqrt2).
        assert equal(w,lin([(prod(t**j for t,j in zip(x,e)),v) for e,v in hp.items()]))
        if x==(1,0,0):
            check=direct_anchor();assert equal(w,lin([(4,check)]))
        z=lin([(x[c],K(axes[c],c,raw)) for c in range(3)])
        result[','.join(map(str,x))]={"support":len(w[0]),"outside_triangle_union":outside(w),"H3_norm_sq":str(F(norm(w),2640**2*2*8072064)),"Y_H3_inner":str(F(inner(z,w),2640*2*8072064))}
        print(x,result[','.join(map(str,x))],file=sys.stderr)
    print(json.dumps({"J2_seed_support":{f'{a},{b}':len(v[0]) for (a,b),v in sorted(J.items())},"D":Ds,"h3_four_times_trace_coeff_support":{f'{a},{b}':len(v[0]) for (a,b),v in sorted(coeff.items())},"J2_on_seed":"960 delta_ab seed","traceless_A_only_matches_all_fixtures":True,"H3_cubic_coefficients":hpc,"direct_anchor_agrees":True,"fixtures":result},indent=2))
if __name__=='__main__':main()
