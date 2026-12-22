# Independent B1 / algebraic-expectation review

2026-12-21 Pacific. Reviewer: ChatGPT, separate from acting Mathematics Project Lead Claude. Reviewed commit d71fb0f15293bb162af13fcf710e72506408ac5e. No modifications to active proof files, workflows, roadmap or qualification status. No Lean toolchain in review workspace; not an independent kernel replay.

## Source provenance

Under research/computational/python-first-20261124/bfss-physical-implication/:

- local-exact/BFSSFixed52AdaptedModeBinding.lean: 1b543f46db4e183b7a689edf5ea4df52a8ccb7cd
- local-exact/BFSSFixed52AdaptedModeBinding.receipt.json: 3c605d1eec1b9fa9226e7d40be6ae2afaa037e4c
- local-exact/o5_singlet_reduction/b1_coefficients_result.json: f4d0bbfadb5fed0b5eb1a573a45cb6f84b40e1f9
- FIXED52_O5_ALGEBRAIC_EXPECTATION_PILOT_2026_12_21.md: b97ce7526a5fc41f18fc15c895ed068a7f96f027
- FIXED52_NATIVE_O5_LEAN_FEASIBILITY_2026_12_21.md: 5f85748ccd2c3953c36f76b76de07e4f59614857
- local-exact/o5_singlet_reduction/lie_closure_K.py: bfea715d3c7d25ced9985bcf99e4fd016aaaefa4
- local-exact/o5_singlet_reduction/invariant_class_mass.py: 52dbdfd8d417c618bc3a94123480e29be453b37b
- local-exact/o5_mass_native_check/ops.py: 4eb2715d6f38e5d2f3f15fc516826202fd09ad36
- Handoff section 38 at pinned commit.

## 1. B1 source and finite algebra: independently passed

The receipt pins the same source blob, reports lean and leanchecker exit 0, 633 seconds, five audited roots with only propext, Classical.choice, Quot.sound. OAI imports were built locally, not restored from qualified closure. The receipt is not an independently observed replay. Classification remains L, not Q. Source inspection finds generic commutator from CAR and correct finite transport through GaussianInt.toComplex. The two representative concrete theorems are genuine operator commutators. They do not yet bind an adapted vacuum, Fock module, scalar part of operators, or seed.

Independent exact-integer JavaScript reimplementation parsed gtab, normT, Htab, Ttab, permT, signT directly from Lean, not Claude's coefficient generator. Nine Clifford words JIIJ, JIJX, JXJZ, JZJZ, JJIZ, JJXX, JJZX, XIII, ZIII independently reproduce all 144 signed-permutation rows. J=[[0,1],[-1,0]], X=[[0,1],[1,0]], Z=diag(1,-1). For modes g_j, compute v = 2i (Gamma_i tensor C_a) g_j, C_a cyclic color skew matrix. With n_k=g_k^*g_k, recover H_kj=g_k^*v/n_k and T_kj=g_k^T v/n_k. Require Gaussian-integer quotients, then reconstruct v=sum_k(H_kj g_k+T_kj conjugate(g_k)).

Executed results:
- 1,152 bilinear/Hermitian CAR scalar checks.
- 31,104 component identities (27*24*48).
- All 9 diagonal-block H flavor-independent, T=0; all 18 transverse H=0, T flavor/orbital flattening rank one.
- Exact agreement with B1 Htab/Ttab and all 324 published H6 entries.
- All 5,184 weighted Hermiticity checks, 9 zero traces, 10,368 weighted transverse skew checks, 10,368 orbital symmetry checks.
- N=diag(n), N H=H* N, N T=-(N T)^T. Because norms 8 and 16 differ, unnormalized H need not be Euclidean Hermitian, and T need not be Euclidean skew. Normalization matters. The Lie algebra convention is iH in su(6), H Hermitian after normalization.

These are C-exact finite checks of source data, not an extension of B1 in Lean.

## 2. Lie closure: upgrade full so(48) to exact finite evidence

Claude's SVD was exploratory. Independently use real Pauli basis X^x Z^z (four-bit masks x,z) tensored with 3x3 color matrices. Products of Pauli basis words are signed single words; the bracket therefore lies in one Pauli block. Maintain echelon bases of 9 color coordinates over F_1009, closing under ad of each input generator. Obtain ranks 8,35,1128 for three diagonal, nine diagonal-block, all 27 generators respectively. The original matrices are real skew, so full dimension 1128 is exact in characteristic zero: every modularly independent iterated-bracket combination lifts to an independent characteristic-zero combination, and 48*47/2 is the ambient upper bound. For smaller sets the modular ranks alone are lower bounds; existing structural upper bounds are separate. No numerical rank tolerance.

The inference "full Lie algebra therefore no smaller expectation computation" is too strong. Full Lie generation is a theorem; an impossibility of restricted-degree/matrix-element reduction is not. The full operator algebra is finite-dimensional on a finite carrier. No useful smaller closure was found by the tested route.

## 3. Independent exact character computation

Spin(9) spinor weights (±1/2)^4, color spin-one weights −1,0,1. Choose the 24 positive-half weights w with first spatial coordinate +1/2. The full spin representation of the 48-dimensional real Majorana space has formal character product_w (e^{w/2}+e^{-w/2}). Use quarter-weight coordinates (1,±1,±1,±1,2c) for each signed summand; exact dynamic programming on 24 factors gives dimension 16777216, 59081 distinct weights, zero-weight multiplicity 14288.

Apply standard Weyl multiplicity formula for B4×A1: signed sum over 768 Weyl terms evaluated at wρ−ρ gives 1. Independently multiply the 17 positive-root factors (1−e^α), whose sparse product has 768 terms, and take the constant coefficient against the character: also 1. Both calculations executed with Python integers; no Howe-model code, rank solver or seed table used. This confirms the character-count route conditional on standard representation facts and native Fock binding. It is not a new native Lean theorem or a direct reconstruction of the frozen seed. Note scaling: all five weight coordinates are in quarter units, so the color shift is 2(c−1) for c=±1, not c−1; the latter incorrectly gives 2. This was caught by correcting the coordinate convention and cross-checking the root product.

## 4. Independent mass interpolation

Retrieved all 15 archived Grams (13 fit and two genuine holdouts) and independently used BigInt rational elimination, solving the entire 13-row system rather than Claude's greedy square subset. All 70 odd entries zero at all fixtures. For the 74 even entries, 404 ordered coefficients (236 allowing symmetry) and 1110 exact comparisons, including 706 checks beyond the minimum number of independent coefficient conditions; 148 at the two holdout fixtures. This reproduces the reported counts. Not a fresh evaluation of native core vectors.

At S3|S3 the archived normalized Gram polynomial is
(297640960/3003)s^3 + (278873520/1001)su + (24868000/91)v.
Values at 001,011,111: 297640960/3003, 4054368800/3003, 5462178320/1001 respectively. These three form a triangular design: rank-one, rank-two equal entries, rank-three equal entries. Determinant 2 for basis (s^3,su,v) in that order. These are particularly simple potential pilot fixtures; no kernel-time result claimed.

Mass Gram blob pins (13 mass_exact_certificates, then native 135/234):
001 17d0822ba03a99e1c4ac540e25ea797602ad462f
011 f0e365cd0a2883168f8fec770cc7dee94c4407c1
012 3ea7cd31efb29daf05bccec975222757526eb4bd
013 22353a730b1ba7d5067b03cc7ee48f4582ea3188
023 48c50757413a11bfefb734ff8dfbd4b01fa59e37
111 462b7100299a7a9e7dc5aae5d79b9f62371848e0
112 cce6d9420417d51cf4d35e365bc1ff4b6d7525d5
113 85b7cb4bb42c0678a70ee4c148b1292f5b73e0b2
114 b05b4cc5c25621701d219740a420aabee3b255c4
122 04211836edbc4df27b96249083b7aeb0429a7f71
123 a3a9dcfa2dadc073ee980d9c7e60f9dc01b7d25d
125 4c4d11e2cb611e6462f958868f590f8ab80fa2da
134 f1a9cf70572bcbd90b3431f357db684498a7f364
135 f7391ed008ce9ef7d60b5c1258d9aaf39ea28e34
234 e2356baeb46d304d259898287ddeea174ce53e6b

## 5. New exact spectral explanation of 151

From the independently checked three H6 matrices for K_00,K_11,K_22, symbolic integer arithmetic gives

det(t I6 − H6(d)) = [t^3 − 4(d0^2+d1^2+d2^2)t − 16 d0 d1 d2]^2.

Each root λ_i of the cubic occurs twice per flavor, eight times across all 24 modes. Their sum is zero. On the standard adapted number-preserving Fock model the one-body lift has weight sums n1λ1+n2λ2+n3λ3, 0≤n_i≤8. The Spin(6)-singlet sector has particle degrees divisible by 4. Thus the candidate weights modulo common shifts (n1−n3,n2−n3), with n1+n2+n3≡0 mod 4, number exactly 151 (executed integer enumeration). For 123 and 135 the cubic is irreducible over Q and has positive discriminant (exact symbolic checks); the only rational linear relation among its roots is their sum, by cyclic Galois permutation. Hence these 151 candidate values are distinct. A possible scalar lift shift does not affect their number. At 001 and 011 the cubic has roots 0,±2 and 0,±2√2; at 111 it has roots 4,−2,−2. Those are simpler spectral pilot cases.

This explains the 151 count exactly as a spectral candidate bound, not a proof that the frozen seed has nonzero projection onto every candidate. Claude's float spectral support and the exact cyclic dimension 151 on that seed remain unverified by this review. Do not claim the stronger assertion without a positive-weight or exact Hankel rank certificate. Full generic spectral reconstruction is not required for finitely many low moments, so the candidate count is not a cost lower bound.

## 6. Executed closure/character verifier (Python, with optional SymPy spectral check)

```python
from collections import deque, Counter
from itertools import product, permutations
from math import prod
p=1009
words=['JIIJ','JIJX','JXJZ','JZJZ','JJIZ','JJXX','JJZX','XIII','ZIII']
def bits(w):
    return tuple(sum((c in letters)<<i for i,c in enumerate(w)) for letters in ['XJ','ZJ'])
def sign(x,z): return (-1)**((x&z).bit_count())
def mm(a,b):
    return [sum(a[3*i+k]*b[3*k+j] for k in range(3))%p for i in range(3) for j in range(3)]
def close(gs):
    bases={}; queue=deque()
    def insert(x,z,v):
        b=bases.setdefault((x,z),{})
        for k,w in sorted(b.items()):
            a=v[k]; v=[(u-a*t)%p for u,t in zip(v,w)]
        if not any(v): return
        k=next(i for i,a in enumerate(v) if a)
        v=[a*pow(v[k],-1,p)%p for a in v]
        b[k]=v; queue.append((x,z,v))
    for x,z,v in gs: insert(x,z,v)
    while queue:
        x,z,v=queue.popleft()
        for y,w,u in gs:
            a,b=sign(y,z),sign(x,w)
            insert(x^y,z^w,[(a*i-b*j)%p for i,j in zip(mm(v,u),mm(u,v))])
    return sum(map(len,bases.values()))
C=[]
for a in range(3):
    c=[0]*9; b,d=(a+1)%3,(a+2)%3
    c[3*b+d]=1; c[3*d+b]=-1; C.append(c)
G=[bits(w) for w in words]
assert all(sign(x,z)==1 for x,z in G)
assert all(sign(x,w)!=sign(y,z) for i,(x,z) in enumerate(G) for y,w in G[i+1:])
dims=[close([(*G[i],C[a]) for a in range(3) for i in inds if not diag or i==a])
      for inds,diag in [(range(3),True),(range(3),False),(range(9),False)]]
assert dims==[8,35,1128]
D=Counter({(0,0,0,0,0):1})
for w in [(1,*s,2*c) for s in product([-1,1],repeat=3) for c in [-1,0,1]]:
    E=Counter()
    for t,m in D.items():
        for s in [-1,1]: E[tuple(a+s*b for a,b in zip(t,w))]+=m
    D=E
assert (sum(D.values()),len(D),D[(0,0,0,0,0)])==(2**24,59081,14288)
rho=(7,5,3,1); terms=[]
for perm in permutations(range(4)):
    parity=(-1)**sum(perm[i]>perm[j] for i in range(4) for j in range(i+1,4))
    for signs in product([-1,1],repeat=4):
        for c in [-1,1]:
            key=tuple(2*(signs[i]*rho[perm[i]]-rho[i]) for i in range(4))+(2*(c-1),)
            terms.append(parity*prod(signs)*c*D[key])
assert len(terms)==768 and sum(terms)==1
roots=[]
for i in range(4):
    roots.append(tuple(4 if k==i else 0 for k in range(5)))
    for j in range(i+1,4):
        for s in [-1,1]:
            roots.append(tuple(4 if k==i else 4*s if k==j else 0 for k in range(5)))
roots.append((0,0,0,0,4))
P=Counter({(0,0,0,0,0):1})
for r in roots:
    Q=P.copy()
    for t,m in P.items(): Q[tuple(a+b for a,b in zip(t,r))]-=m
    P=Counter({t:m for t,m in Q.items() if m})
assert len(P)==768 and sum(m*D[tuple(-a for a in t)] for t,m in P.items())==1
assert len({(a-c,b-c) for a,b,c in product(range(9),repeat=3) if (a+b+c)%4==0})==151
print(dims,len(D),sum(terms),'PASS')
```

For spectral replay use the pinned B1 JSON H6 entries at (0,0),(1,1),(2,2), convert Gaussian integers to exact SymPy complex values, form symbolic linear combination and expand charpoly minus the displayed cubic square; it is zero. Check weighted Hermiticity with diag(16,8,16,16,8,16). For 123 and 135 use Poly.is_irreducible and discriminant.

## 7. Recommendation

B1 supported; exact extension all 27 is worth preserving for later candidate scope. Seed uniqueness character route supported, favor scoping standard multiplicity/completeness bridge before large direct rank certificates. No native Lean toolchain here; no repeat of performance measurements, full O5 CRT replay, seed spectral projection computation, or claim of new Q evidence. Do not infer a universal complexity lower bound from the tested kernel benchmark. For the bounded pilot consider degenerate fixtures 001,011,111 and a verified structured-operator certificate, or alternative scalar margin proof (existing error-budget memo); no cost reduction yet demonstrated. Acting lead retains choice. Preserve independent results without reopening BV/BW.
