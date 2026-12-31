#!/usr/bin/env python3
"""Exact finite controls for the SU(2) separated fast oscillator.

Uses the pinned literal gamma parsing helper check_bmn_spin.py. Verifies
the anchor square coefficient and Weyl sign; no PDE or Lean replay.
"""
import argparse
import hashlib
import itertools as it
import json
from pathlib import Path
from fractions import Fraction as F
import check_bmn_spin as bm

BASE="0132eb435244804afb846def0e10a3c10302f93c"
DONOR_SHA="d2ff58739227a62dc6bc12b7f3e3d509e9bd65da"

def require(ok, message):
    if not ok:
        raise AssertionError(message)

def inversions(word):
    return sum(a>b for k,a in enumerate(word) for b in word[k+1:])

def label(a,c):
    return 2*(3*(a//2)+c)+a%2

def audit(root):
    raw=Path(bm.__file__).read_bytes()
    require(hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==DONOR_SHA,
            "literal gamma helper unchanged")
    sources=bm.read_sources(root)
    src=sources["SU2RealGammaProbe.lean"]
    perm=bm.table(src,"perm","private def sign")
    sign=bm.table(src,"sign","private def gammaInt")
    G=[[[sign[a][i] if perm[a][i]==j else 0 for j in range(16)]
        for i in range(16)] for a in range(9)]
    I=bm.I
    high=sum(1<<i for i in range(8,16))
    low=(1<<8)-1
    require(G[8]==[[int(i==j)*(1 if i<8 else -1) for j in range(16)]
                   for i in range(16)], "anchor polarization")
    J=bm.mm(G[7],G[8]) # the spin lift at a spatial half-turn
    targets=[[i for i in range(16) if J[i][j]] for j in range(8,16)]
    require(targets==[[i] for i in range(8)], "half-turn maps negative to positive")
    oriented_spin_sign=(-1)**8
    require(all(J[i][i+8]==-1 for i in range(8)), "spin wedge determinant")
    T=bm.mm(bm.mm(G[0],G[1]),G[2])
    _,pf=bm.matching(T)
    require(pf==1,"slow T vacuum parity")
    # A half-turn of color about axis 0 has lift up to the sign of each
    # bivector: product alpha=0,...,15 Gamma_(alpha,1) Gamma_(alpha,2).
    # Reversing all 16 bivector signs has no effect.
    full_word=[label(a,c) for a in range(16) for c in (1,2)]
    fast_then_slow=[label(a,1) for a in range(16)]+[label(a,2) for a in range(16)]
    require(set(full_word)==set(fast_then_slow), "same Clifford support")
    reordering_sign=(-1)**(inversions(full_word)+inversions(fast_then_slow))
    require(reordering_sign==1,"Weyl lift factor sign")
    # Apply product of fast Gamma_(alpha,1)=i(c†_alpha-c_alpha)
    # to occupied wedge mask, using the standard JW order.
    def fast_weyl(mask, axes=range(16)):
        phase=0
        for a in reversed(list(axes)):
            phase+=2*(mask&((1<<a)-1)).bit_count()
            phase+=1 if not(mask>>a&1) else 3
            mask ^= 1<<a
        return mask,phase%4
    require(fast_weyl(high)==(low,0) and fast_weyl(low)==(high,0),
            "Weyl fast wedge sign")
    require(fast_weyl(high,range(15))[0]!=low,"missing Weyl factor control")
    native_word=[label(a,c) for a in range(16) for c in (0,1)]+[label(a,2) for a in range(16)]
    require(sorted(native_word)==list(range(48)),"full split support")
    split_phase=(-1)**inversions(native_word)
    require(split_phase==1,"grade factorization")
    # Anchor fast charge square: homogeneous quadratic in the real spinor.
    tests=I+[bm.va(I[i],I[j]) for i,j in it.combinations(range(16),2)]
    for w in tests:
        nw=bm.dot(w,w)
        sv=bm.dot(w,bm.mv(G[8],w))
        A=[bm.mv(G[i],w) for i in range(8)]
        B=[bm.mv(G[i],bm.mv(G[8],w)) for i in range(8)]
        for i,j in it.product(range(8),repeat=2):
            require(bm.dot(A[i],A[j])==int(i==j)*nw,"fast kinetic Gram")
            require(bm.dot(B[i],B[j])==int(i==j)*nw,"fast potential Gram")
            require(bm.dot(A[i],B[j])==int(i==j)*sv,"fast mixed Gram")
        # 2 Sym(sum A_i B_i^t) = s I - |w|² gamma_e.
        lhs=[[sum(a[p]*b[q]+a[q]*b[p] for a,b in zip(A,B))
              for q in range(16)] for p in range(16)]
        rhs=bm.add(bm.scale(sv,I),bm.scale(-nw,G[8]))
        require(lhs==rhs,"fast differentiated matrix")
    # At an anchor b parallel to chart axis, radial derivative of real
    # normalized Gaussian is (4-sum z_j²/2)/|b|, z=sqrt(omega)t.
    # Under the squared Gaussian, E(z^2)=1/2, E(z^4)=3/4.
    d=16
    mean=F(4)-F(d,4)
    var=F(1,4)*d*(F(3,4)-F(1,4))
    require(mean==0 and var==2,"radial derivative level-two norm")
    return dict(baseline=BASE,helper_blob=DONOR_SHA,
                spinor_quadratic_polarization_tests=len(tests),
                negative_anchor_mask=hex(high),opposite_anchor_mask=hex(low),
                spin_halfturn_wedge_sign=oriented_spin_sign,
                gauge_weyl_factor_reordering_sign=reordering_sign,
                gauge_weyl_wedge_phase_i_power=fast_weyl(high)[1],
                slow_T_pfaffian=pf,split_native_parity_sign=split_phase,
                radial_gaussian_residual_norm_squared_times_radius_squared=str(var/2),
                missing_factor_control="detected",
                scope="literal finite coefficient and sign checks; analytic oscillator and domain arguments separate")

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("root",type=Path)
    p.add_argument("--output",type=Path)
    args=p.parse_args()
    raw=json.dumps(audit(args.root),indent=2,sort_keys=True)+"\n"
    if args.output: args.output.write_text(raw)
    else: print(raw,end="")
