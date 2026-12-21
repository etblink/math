# RI-LEAN-07 — Independent FIXED52 reuse assessment

2026-12-21 Pacific. Separate review of RI pinned revision 0712ec3f024da95e74fe63b435e360e16067c755 and mathematics checkpoint 7ca4ee1c4. Claude remains acting Mathematics Project Lead. This record does not edit the active proof, workflows, qualification labels, roadmap or RI project. No new Lean execution.

## 1. Evidence and provenance

- RI [receipt](https://github.com/etblink/relational-intelligence/blob/0712ec3f024da95e74fe63b435e360e16067c755/research/formal/RI_LEAN_07_RESULTS.md), blob fe2032bf3eacf8245b73c1aa7da70267a56cefe8.
- [Integral theorem](https://github.com/etblink/relational-intelligence/blob/0712ec3f024da95e74fe63b435e360e16067c755/research/formal/RI_LEAN_07_Integral.lean), blob 6447682467ce6ca9a2a52b5af6462e2568af9633; integral consumer blob b5d58e07906bb6b178773e7db8cac17f4b424c3f; extractor blob 3c07742f5da7dbb6528fa6d19afad1372c4b2c92.
- [Structural argument](https://github.com/etblink/relational-intelligence/blob/0712ec3f024da95e74fe63b435e360e16067c755/research/provenance/fixed52_column_transfer/structure/README.md), blob c6a5a9d47b9bbb0f6720129c68b30df2dbc45704.
- RI run 50726442543, job 156530263337: inspected decoded log; all seven root reports list propext, Classical.choice, Quot.sound; RI_LEAN_07_INTEGRAL_STRICT_PASS. Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. Compiled donor excerpts and separate consumer; no separate leanchecker replay. The source extractor verifies complete donor file digests before extracting. WeightedMoments and Stein at donor revision 2ccbd0cd12de776adc1620baa591a7a110dca4b8 have identical blobs to the math checkpoint: ff71758e8cb2abef6139b1101a597981e0e3fc1b and a28ca718bcc4ba7377db6b6af2321eb060fa6517. Canonical definitions agree by source inspection; importing the full canonical environment and strict replay remain untested. RI's standalone qualification is not a math qualification.
- BW run 50716249847: API confirms all steps completed successfully, including strict integrated build and leanchecker. Math handoff §§30,33–36 and O5 discharge memo confirm A+C existence, Q conditional BW only; not unconditional Lean. The exact evaluation backend was not independently replayed in this review. Current model validation is numerical, including vector-sector highest-weight Fock simulation. Exact small model binding and universal native proof remain open.
- Atlas V7 inspected (168 records); latest handoff and exact discharge memo take precedence over atlas lag. Milestone API query was unavailable via connector; no claim about issue-milestone counts.

## 2. Independent mathematical assessment

Let x,y,z be the three columns and v the coordinate variance (v=1/2 in FIXED52). Define w=||z||² y−(y·z)z, so w·z=0. Q=x·w; T=w·∇_x. Condition on y,z. Since w is independent of x, scalar Gaussian integration by parts gives E[Q f]=v E[T f]. The cited Lean proof is correct: T kills the four other relevant generators and T(||x||²)=2Q. Iterated application to Q ||x||^(2p) b with T b=0 establishes weighted cancellation by induction.

There is a stronger elementary geometric explanation. If w≠0, the conditional reflection R_w x=x−2(x·w)w/||w||² preserves ||x||, x·z and the independent isotropic law of x, and reverses Q. For polynomial b with T b=0, b is constant along lines parallel to w, so it is invariant under R_w. Thus E[Q^(2j+1) h(||x||²)b]=0 whenever integrable, even without a Gaussian law: any independent spherical x suffices, with y,z jointly arbitrary. If w=0, Q=0. This is a conditional reflection cancellation, not a claim that the shear flow of T preserves Gaussian measure. T is locally nilpotent on coordinate polynomials (coefficients independent of x); its kernel consists of polynomials invariant under x→x+t w. On the open stratum w≠0 this is a translation direction in the residual space orthogonal to z. Q² need not cancel.

More vectors: condition on the other vectors, project a distinguished vector y orthogonally off their chosen span S, and reflect the independent spherical x across the residual direction. Multiplying by the Gram determinant on full-rank strata yields polynomial residuals through cofactors. Rank-deficient strata require separate handling; the projection formulation itself covers them. This generalizes the forward cancellation, not the three-edge classification.

Diagonal identity: for a polynomial F homogeneous of coordinate degree e in column a, Stein applied to each x_ia F and summed gives E[G_aa F]=v(n+e)E[F] by Euler. Canonical donor already contains the stronger coordinate Stein identity and arbitrary positive-definite row covariance recursion. A diagonal extraction lemma and column-permutation lemma are straightforward corollaries; no new moment infrastructure needed. General independent columns with differing isotropic variances retain transfer and diagonal extraction with v_a; permutation of unequal variances requires transporting labels. Conditional reflection extends beyond Gaussian; the radial factor formula generally does not.

Counterexamples:
- Omitting the opposite diagonal: at n=9,v=1/2, E[G01 G02 G12]=9/8 whereas E[G02²G12²]=99/16 (with G22 the equality holds).
- Higher angular powers cannot use first-power rule: F_n(2,0,0)=1/n versus F_n(0,1,1)=0.
- Correlated colors: y,z iid N(0,v I_n), x=ρ y+√(1−ρ²)ε with independent ε of same law and 0<ρ<1. E[Q]=ρ E[||y||²||z||²−(y·z)²]=ρ v² n(n−1)>0 for n≥2. Full nonsingular covariance; transfer fails even with all free exponents zero. Hence cannot apply RI transfer indiscriminately to FIXED52 pair Gaussian precision K.
- Unrestricted converse across radial multisets false: v=1, E[G00]=E[G01²]=n. At n=1 all admissible angular moments equal 1, so classification across dimensions is not classification at a fixed dimension.

The structural paper's matched-radial converse is separate from the verified forward equality. Its angular rational-function/pole argument was read, but no new universal formal proof or independent exhaustive review of that converse is claimed.

## 3. Independent executed exact check

No RI recurrence or stored values imported. Use scalar Gaussian integration by parts in the first available column, strip diagonals by Euler, then recur on the first off-diagonal. The following Python code was executed in a separate workspace (assertions enabled).

```python
from functools import lru_cache
from fractions import Fraction as F
@lru_cache(None)
def moment(p,q,r,i,j,k,n=9):
    if min(p,q,r,i,j,k)<0: return F(0)
    if p: return F(n+2*(p-1)+i+j,2)*moment(p-1,q,r,i,j,k,n)
    if q: return F(n+2*(q-1)+i+k,2)*moment(p,q-1,r,i,j,k,n)
    if r: return F(n+2*(r-1)+j+k,2)*moment(p,q,r-1,i,j,k,n)
    if i:
        return F(i-1,2)*moment(0,1,0,i-2,j,k,n)+F(j,2)*moment(0,0,0,i-1,j-1,k+1,n)
    if j: return F(j-1,2)*moment(0,0,1,0,j-2,k,n)
    if k: return F(k-1,2)*moment(0,0,1,0,0,k-2,n)
    return F(1)
def compositions(n,k):
    if k==1:
        yield (n,)
    else:
        for j in range(n+1):
            for t in compositions(n-j,k-1): yield (j,)+t
I=[t for d in range(12) for t in compositions(d,6)]
NZ=[t for t in I if moment(*t)]
def key(t):
    p,q,r,i,j,k=t
    a=tuple(sorted((i,j,k)))
    if a[0]==1: a=(0,a[1]+1,a[2]+1)
    return tuple(sorted((2*p+i+j,2*q+i+k,2*r+j+k))),a
K={}
for t in NZ:
    z=moment(*t)
    if key(t) in K: assert K[key(t)]==z
    K[key(t)]=z
tests=0
for p,q,r,i,j,k in I:
    if i==1 and r>0:
        assert moment(p,q,r,i,j,k)==moment(p,q,r-1,0,j+1,k+1)
        tests+=1
assert (len(I),len(NZ),len(K),tests)==(12376,3430,415,2002)
groups={}
for t in NZ:
    sig=tuple(moment(*t,n=n) for n in range(1,13))
    r,a=key(t)
    q=groups.setdefault(r,{})
    if sig in q: assert q[sig]==a
    q[sig]=a
assert sum(map(len,groups.values()))==415
assert moment(0,0,0,1,1,1)==F(9,8)
assert moment(0,0,1,1,1,1)==F(99,16)
```

The observed results were 12,376 indices, 3,430 nonzero, 415 structural classes, 2,002 first-power transfers passed and 415 exact signatures within matched radial multisets across dimensions 1..12. Since Gaussian moments of Gram degree <=11 are polynomial in n of degree <=11, these signatures also distinguish all such polynomials in this bounded domain. This is not a proof of the converse for unbounded degrees. Complete domain differs from WD-02's 3,405 consumer indices. We did not independently recompute the 523 literal graph components or 414 disconnected pairs.

## 4. Priority decision and reuse boundary

The canonical W2 correlated covariance recursion, moment uniqueness, Gram recursion, Stein–Haff, CH/power-sum reduction and BV table are already qualified for the actual Gaussian consumers. BV and BW are done; the outstanding native burden is O5 source identity evaluation and source binding, not Gaussian moment computation. RI's forward theorem is a specialized consequence of coordinate Stein, but its compact transfer and structural class description are useful explicit reductions. No claim that a specific duplicate theorem exists in the canonical repo beyond the stronger donors inspected.

**PRESERVE_FOR_REUSE; DO_NOT_REOPEN_BV_OR_BW.** No immediate proof-cost reduction demonstrated. Do not introduce RI's 415-class cache into the correlated Gaussian consumer without a covariance-aware proof and measured cost benefit. Qualify diagonal extraction and permutations as independent reusable lemmas only when a concrete consumer justifies it. Use canonical imports, exact pins and replay; avoid namespace duplication from donor extraction.

For Claude: keep focus on the S_(4^m,2) vector model, explicit isometric intertwiner, exact seed binding, exact model operator identities and eventual finite certificates; the reported 7,898-dimensional singlet and vector reduction have not yet removed all full Fock simulation. Begin Lean feasibility with one minimal binding lemma; do not certify a numerical model by agreement alone. Character uniqueness or modular rank proof needs an explicit integral/localized ring reduction with denominators invertible and a nonzero minor. No need to redirect Claude to RI moment compression. For RI: conditional reflection is a useful example of structure reducing inference without reconstructing the full distribution. Treat analogy to relational intelligence as a research example, not validation of an architecture or metaphysics.

Disposition: independent analytical/finite computational reuse review; no native math theorem status change, no CI dispatch, no alteration to Claude's files. 
