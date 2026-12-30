"""Exact literal gamma/Casimir and Ward reduction checks, 2026-12-30.

Independent of Claude's Kronecker construction: parse the signed rows bound
to the actual Lean gamma. Frozen reconstruction read only for comparisons.
NumPy is used exclusively with bounded int64 entries; rational coefficients
use Fraction. Run with assertions enabled.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import hashlib
import json
from pathlib import Path
import re
import numpy as np

LOCAL = "research/computational/python-first-20261124/bfss-physical-implication/"
INPUTS = {
    "gamma": ("lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSMSYPythonGammaRows.lean", "818ff344566c2f2552a30591d92fb7f718efe866"),
    "manifest": (LOCAL+"LITERAL_FIXED52_TRIAL_001.json", "1737fd8df46d561530ccc7b8cd3d7f3bc223148d"),
    "records": (LOCAL+"local-exact/reconstruction_13fit_2hold.json", "aef623abeed41d60c3c5ce1462c26a4582364964"),
    "anchor": ("research/zero-modes-20261223/checks/fixed52_packed_anchor_pilot.json", "00db6276e58bc13b3856b2a3fd3bc8396d88891a"),
}

def pinned(root, key):
    path, sha = INPUTS[key]
    data = (root/path).read_bytes()
    assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest() == sha
    return data.decode()

def literal_gamma(s):
    def table(name):
        body = s.split("private def "+name,1)[1]
        rows = re.findall(r"\|\s*(\d+)\s*=>\s*!\[([^\]]+)\]", body)[:9]
        assert [int(i) for i,_ in rows] == list(range(9))
        return [[int(n) for n in re.findall(r"-?\d+", row)] for _,row in rows]
    p, a = table("sourcePerm"), table("sourceSign")
    g = np.zeros((9,16,16), dtype=np.int64)
    for i in range(9):
        assert sorted(p[i]) == list(range(16)) and set(a[i]) <= {-1,1}
        g[i,np.arange(16),p[i]] = a[i]
    return g

def comm(a,b): return a@b-b@a

def exact_matrices(g):
    I16,I3 = np.eye(16,dtype=np.int64), np.eye(3,dtype=np.int64)
    E = np.zeros((3,3,3),dtype=np.int64)
    for p,s in [((0,1,2),1),((1,2,0),1),((2,0,1),1),((0,2,1),-1),((2,1,0),-1),((1,0,2),-1)]:
        E[p]=s
    for i,j in product(range(9),repeat=2):
        assert np.array_equal(g[i],g[i].T)
        assert np.array_equal(g[i]@g[j]+g[j]@g[i],2*(i==j)*I16)
    assert np.array_equal(np.linalg.multi_dot(list(g)),-I16)
    K={(i,a):np.kron(g[i],E[a]) for i,a in product(range(9),range(3))}
    C=[np.kron(I16,E[a]) for a in range(3)]
    S={(i,j):np.kron(g[i]@g[j],I3) for i,j in combinations(range(9),2)}
    unit=lambda a,b: np.outer(I3[a],I3[b])
    # The skew matrix of the literal A_de correction after the scalar is removed:
    # F-F^T, F=gamma_i gamma_j tensor E_ab. Compare with the commutator.
    negative=Counter()
    for (i,a),(j,b) in product(K,repeat=2):
        mat=np.kron(g[i]@g[j],unit(a,b))
        rot=2*(a==b)*np.kron(g[i]@g[j]-(i==j)*I16,I3)
        col=2*(i==j)*np.kron(I16,unit(a,b)-unit(b,a))
        c=comm(K[i,a],K[j,b])
        skew=mat-mat.T
        assert np.array_equal(skew,c+rot+col)
        for name,wrong in [("reverse_commutator",-c+rot+col),("omit_rotation",c+col),("omit_colour",c+rot)]:
            if not np.array_equal(skew,wrong): negative[name]+=1
    for (i,j),R in S.items():
        for (k,a),M in K.items():
            assert np.array_equal(2*comm(R,M),-4*((k==i)*K[j,a]-(k==j)*K[i,a]))
    for a,b in combinations(range(3),2):
        R=np.kron(I16,unit(a,b)-unit(b,a))
        for (i,k),M in K.items():
            assert np.array_equal(2*comm(R,M),-2*((k==a)*K[i,b]-(k==b)*K[i,a]))
    fam={"K":list(K.values()),"C":C,"S":list(S.values())}
    # Each entry is a signed permutation or zero; the alternating sums
    # are at most 3*36 in absolute value, well inside int64.
    Q=np.array(list(combinations(range(48),4)),dtype=np.int64)
    A,B,D,H=Q.T
    alt={}; scalar={}
    for n,Ms in fam.items():
        v=np.zeros(len(Q),dtype=np.int64)
        scalar[n]=0
        for M in Ms:
            assert np.array_equal(M,-M.T) and int(abs(M).max())<=1
            v+=M[A,B]*M[D,H]-M[A,D]*M[B,H]+M[A,H]*M[B,D]
            scalar[n]+=int((M*M).sum())//2
        alt[n]=v
    assert np.array_equal(alt["K"],-3*alt["C"]-alt["S"])
    assert scalar["K"]+3*scalar["C"]+scalar["S"]==1440
    # For X_M=i theta^T M theta, double commutator is X_(-4[N,[N,M]]).
    eigenvalues={}
    for n,Ms in fam.items():
        d={"K":200,"C":8,"S":128}[n]
        for M in K.values():
            out=-4*sum(comm(N,comm(N,M)) for N in Ms)
            assert np.array_equal(out,d*M)
        eigenvalues[n]=d
    return {"literal_gamma_rows":144,"casimir_quadruples":len(Q),"B_basis_pairs":729,
            "rotation_covariance_pairs":len(S)*len(K),"colour_covariance_pairs":3*len(K),
            "sum_K_sq_scalar":1440,"double_commutator":eigenvalues,"negative_controls":dict(negative)}

def coeff(r):
    return {tuple(c["exponents"]):F(c["coefficient"]) for c in r.get("coefficients",[])}

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--root",type=Path,default=Path("."))
    args=ap.parse_args()
    gamma=literal_gamma(pinned(args.root,"gamma"))
    evidence=exact_matrices(gamma)
    manifest=json.loads(pinned(args.root,"manifest"))
    rec=json.loads(pinned(args.root,"records"))["records"]
    anchor=json.loads(pinned(args.root,"anchor"))
    m2=F(80,3)
    m4=next(F(r["normalized_Y_even_moment"]) for r in anchor["moments"] if r["power"]==2)
    assert m4==F(48512,33)
    t0=F(720); t1=F(644); d=F(100); g=(t0+t1-d)/2
    # Here Y=K/sqrt(2). g is the sandwich sum coefficient on Y(x)s.
    lap_m4=m2*(4*t0+4*t1+4*g)
    u4=(lap_m4-116*m4)/32
    tau22=m2*(2*t1+2*g)
    lap_P3=2*(t0+t1+g)
    tau13=(lap_m4-lap_P3*m2)/2
    beta1=g-t0+64+8
    assert (u4,tau22,lap_P3,tau13,beta1)==(F(14568,11),F(204160,3),3992,F(159680,3),-16)

    rows={}
    for r in manifest["rows"]:
        rows.setdefault(f"{r['width']},{r['degree']}",[]).append(r)
    def get(section, power, exponents):
        m=[int(r["coefficient"]) for r in rows[section] if r["seed"]=="S" and r["power"]==power and r["exponents"]==exponents]
        assert len(m)==1
        return m[0]
    deg=lambda s:int(s.split(",")[1])
    c1=lambda s:get(s,1,[0,0,0])
    c2=lambda s:get(s,2,[0,0,0])
    c3=lambda s:get(s,3,[0,0,0])
    cr=lambda s:get(s,1,[1,0,0])
    results=[]
    def check(family,r,pred,basis):
        pred={k:v for k,v in pred.items() if v}
        assert coeff(r)==pred,(family,r["pair"],coeff(r),pred)
        results.append({"family":family,"pair":r["pair"],"basis":basis,"coefficients":{",".join(map(str,k)):str(v) for k,v in pred.items()}})
    masses={tuple(r["pair"]):r for r in rec["mass"]}
    for family in ("mass","tau","y","beta"):
        for r in rec[family]:
            l,q=r["pair"]; a,b=deg(l),deg(q)
            if family=="beta" and b==1:
                # bG is twice frozen beta. This is a DEPENDENCE on mass,
                # not a proof of the mass source identity for other sections.
                m=masses.get((l,q),masses.get((q,l)))
                check(family,r,{k:F(-8)*v for k,v in coeff(m).items()},"beta_right_one_from_mass")
            elif (a,b)==(2,2):
                if family=="mass": check(family,r,{(2,0,0):c2(l)*c2(q)*m4,(0,1,0):c2(l)*c2(q)*u4},"degree_two")
                if family=="tau": check(family,r,{(1,0,0):c2(l)*c2(q)*tau22},"degree_two")
            elif {a,b}=={1,3} and family in ("mass","tau"):
                l,q=(l,q) if a==1 else (q,l)
                if family=="mass":
                    check(family,r,{(2,0,0):c1(l)*(c3(q)*m4+cr(q)*m2),(0,1,0):c1(l)*c3(q)*u4},"degree_one_three")
                else:
                    check(family,r,{(1,0,0):c1(l)*(c3(q)*tau13+cr(q)*29*m2)},"degree_one_three")
            elif {a,b}=={1,2} and family=="y":
                l,q=(l,q) if a==1 else (q,l)
                check(family,r,{(2,0,0):c1(l)*c2(q)*m4,(0,1,0):c1(l)*c2(q)*u4},"degree_one_two_y")
    counts=Counter((r["basis"],r["family"]) for r in results)
    assert counts=={("degree_two","mass"):3,("degree_two","tau"):3,("degree_one_three","mass"):4,("degree_one_three","tau"):4,("degree_one_two_y","y"):4,("beta_right_one_from_mass","beta"):32}
    pure={sec for sec,rs in rows.items() if all(r["seed"]=="S" for r in rs)}
    blocks={}
    for fam,extra in (("mass",0),("y",1)):
        pairs=[r for r in rec[fam] if set(r["pair"])<=pure]
        by_power=Counter()
        for r in pairs:
            l,q=r["pair"]
            if (deg(l)+deg(q)+extra)%2==0:
                # Largest actual Y power, not including scalar invariant multipliers.
                n=max(x["power"] for x in rows[l])+max(x["power"] for x in rows[q])+extra
                by_power[n]+=1
        blocks[fam]={"pairs":len(pairs),"nonparity_zero":sum(by_power.values()),"largest_required_moment_counts":dict(sorted(by_power.items()))}
    print(json.dumps({"input_git_blobs":{v[0]:v[1] for v in INPUTS.values()},
                      "finite_checks":evidence,"Y_m4":str(m4),"Y_m4_U":str(u4),"lap_Y3_S":str(lap_P3),
                      "tau_Y_Y3_S":str(tau13),"tau_Y2_Y2_S":str(tau22),"beta_native_right_Y":str(beta1),
                      "counts":{"/".join(k):v for k,v in sorted(counts.items())},
                      "pure_S_moment_scope":blocks,"checks":results},indent=2))

if __name__=="__main__":
    main()
