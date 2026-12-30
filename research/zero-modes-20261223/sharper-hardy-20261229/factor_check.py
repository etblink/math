"""Exact quadratic coefficient identity for literal tau blocks (all X).
No sampling: compare basis vectors and pair sums, equivalent to all coefficients.
Uses integers with unnormalised projectors R=192P throughout.
"""
import itertools,json,sys
from pathlib import Path
import numpy as np
from anchor_chiral_basis import matrices
gamma=matrices(Path(sys.argv[1]).read_bytes()).astype(object)
I=np.eye(16,dtype=object)
D=sum(gamma[i]@gamma[i+1] for i in range(0,8,2)); B=-D@D
scale=192
R=[3*(B-4*I)@(B-16*I),4*B@(16*I-B),B@(B-4*I)]
assert np.array_equal(sum(R),scale*I)
for i,j in itertools.product(range(3),repeat=2):
    assert np.array_equal(R[i]@R[j],scale*R[i] if i==j else 0*I)
    assert np.array_equal(R[i].T,R[i])
assert [int(np.trace(p)//scale) for p in R]==[6,8,2]
# The actual Lean donor n is 4P (not the polynomial scale 192P).
assert all(np.all(r%48==0) for r in R)
n=[r//48 for r in R]
assert np.array_equal(sum(n),4*I)
C=[sum(7*gamma[j] if k==i else -7*gamma[i] if k==j else 2*gamma[k]@gamma[i]@gamma[j] for i,j in ((0,1),(2,3),(4,5),(6,7))) for k in range(9)]
H=[*gamma[:8],0*I]
def check(x,coefficient=144):
    x=list(x);V=sum(x[k]*C[k] for k in range(9));U=sum(x[k]*H[k] for k in range(9))
    T=sum(z*z for z in x[:8]);s=x[8]**2;L=V@V.T
    # scale^3 P1 L P1 = scale^3 (base P1 + coefficient P1 U P2 U^T P1)
    lhs=scale*R[1]@L@R[1]
    rhs=scale**2*(25*T+16*s)*R[1]+coefficient*R[1]@U@R[2]@U.T@R[1]
    # Economical directly reusable integer identity with ChargeProjectors.n:
    simple=np.array_equal(n[1]@L@n[1],4*(25*T+16*s)*n[1]+4*coefficient*U@n[2]@U.T)
    return (np.array_equal(lhs,rhs) and simple,
            np.array_equal(R[0]@L@R[0],scale*81*T*R[0]),
            np.array_equal(R[2]@L@R[2],scale*(T+64*s)*R[2]))
for k in range(8):
    assert np.array_equal(R[1]@gamma[k]@R[2],scale*gamma[k]@R[2])
for k,l in itertools.product(range(8),repeat=2):
    assert np.array_equal(gamma[k].T@gamma[l]+gamma[l].T@gamma[k],2*I if k==l else 0*I)
E=np.eye(9,dtype=object)
points=[*E]+[E[k]+E[l] for k,l in itertools.combinations(range(9),2)]
assert len(points)==45
for x in points:assert all(check(x))
assert not check(E[0],143)[0]
# Wrong cross-term control: mixed 0/1 or 0/2 sign change in H only, not in C.
def wrong_mixed(x):
    V=sum(x[k]*C[k] for k in range(9))
    U=sum(x[k]*H[k]*(-1 if k==0 else 1) for k in range(9))
    T=sum(z*z for z in x[:8]);s=x[8]**2
    return np.array_equal(scale*R[1]@V@V.T@R[1],scale**2*(25*T+16*s)*R[1]+144*R[1]@U@R[2]@U.T@R[1])
bad=sum(not wrong_mixed(x) for x in points)
assert bad>0
# Polynomial identity checks are integer exact. 45 sites unisolvent on homogeneous quadratic 9-var polys.
out=dict(gamma_blob="b9b8192055c70f0d001d7982669b9823c55562ed",scale=scale,
         projector_ranks=[6,8,2],quadratic_basis_checks_each_block=len(points),lean_n1_simplified_identity_checks=len(points),
         transverse_image_checks=8,clifford_checks=64,
         wrong_143_control_rejected=True,wrong_mixed_sign_rejections=bad)
print(json.dumps(out,indent=2))
