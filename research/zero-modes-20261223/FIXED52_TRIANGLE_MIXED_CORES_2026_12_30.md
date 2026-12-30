# FIXED52: the same 18 triangle tensors carry all three core families

2026-12-30 Pacific. Lead continuation from the Assistant's [triangle proof](../zero-modes-claude-triangle-20261230/TRIANGLE_MOMENTS_AND_PARITY_2026_12_30.md), commit `c8edaab0e196d11f68359fd029b2123764d549a7` (additive, parent `e1fadc3892cc93bf84995b663ea5e74ed3b61565`). The 28 added files are integrated unchanged; all 20 Lean file SHA256s match the local receipt, which reports 55 standard-axiom roots, 20 zero leanchecker exits, 19 theorem and 2 data controls rejected. The 879 compiled checkout donors were reused, with two source-less modules in transitive closure (only one imported directly); archive expiry remains 2027-03-19. This is L, not independent Lead Lean replay or qualification. Previous coefficient gauge convention clarified: the powers in compression.json act on coefficients, the inverse powers on basis vectors.

All six pure moments and the four-family parity theorem are L. Of 1024 ordered O5 premises in mass, y, tau, beta, 636 now hold unconditionally (180,176,144,136), including 512 parity zeros. Do not repeat those proofs.

New work in this note is **A+C** (paper reductions and exact integer/rational computation, not Lean). It determines all mass and y records by extending the very same eighteen tensor representatives to Phi and H3. No zero mode, full O5 premise, gate, or new qualification. Original FIXED52 target and the conditional sharp Hardy endpoint `23A<10M` (L) remain in force.

## 1. Four six-mode components, then return to the eight triangles

Retain the literal diagonal coordinates a,b,c at axes (8,0),(7,1),(0,2). Write Z=√2Y, K_ia as in the literal source; w is the raw integer seed of squared norm 8072064, s0=w/√8072064. The source [BFSSFixed52PolynomialCores.lean](../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSFixed52PolynomialCores.lean), blob 13807f90e711af6b2d9d807bc3abab3d2ece7f3b, defines

    A_dc = a_d K_(i_d,c) - a_c K_(i_c,d), d<c
    B = Σ_(d<c) A_dc²
    Q = (160 s - Z² - B) Z w
    Phi(x)s0 = Q / (√2 √8072064)

Here and below a_0=a,a_1=b,a_2=c, i=(8,7,0), s=Σ a_d². The order BZ, not ZB, is essential. The full set of nine K_(i_d,c) pairs (all colors for three axes) still has number-conserving packed hops, proved by the same paired endpoint-bit test as before. Their union graph has exactly four connected components of six modes:

    (0,1,2,12,13,14), (3,4,5,15,16,17),
    (6,7,8,18,19,20), (9,10,11,21,22,23).

Each combines two of the earlier triangles. More precisely, the distinct-edge graph on each six-mode component is K_{2,2,2}: all pairs of different colors are connected, with two vertices of each color, giving 12 distinct edges. This is the **octahedral graph** (four components, 48 distinct edges in total). The graph check uses the literal paired-edge table. This extends the earlier triangle observation, still only in this basis and for this restricted collection of field operators. All four local occupations are conserved. The raw seed lives in exactly seven such sectors, (k,k,k,k), k=0..6; the union dimension is Σ_k binom(6,k)^4=263844. This reduces the source Phi contraction even before applying the compression. The packed C generators (same bilinear with identity gamma) preserve those sectors and annihilate the seed. The commutator test on Z w gives [C_(3-d-c),Z] Z w = ±2i A_dc Z w, with signs (-,+,-) in pair order 01,02,12. It is not a full all-vector kernel proof yet; the CAR bracket and literal color matrices give the analytic route. No improvement from replacing B with a long commutator word has been established.

Compute Q as a cubic vector-valued polynomial directly (all ten coefficient arrays, with no fitted values). Every coefficient vanishes outside the previous 132002-mask union of 226 triangle occupation sectors, although individual off-diagonal K hops do not. This is stronger than the four-block bound. At (111) support of Q is 115710 (BZw has 120846), ||Phi s0||²=1993063680/143. At (123), Q has 123614 nonzero coordinates. Each coefficient's support and exact norm are in phi_probe.json. Because the coefficient vectors are all supported in the old union, every Y-power of Phi can be evaluated there by the existing proved triangle rule. This is C and an analytical consequence of the polynomial decomposition, not yet L.

## 2. Ordered H3 spatial trace reduces to nine fixed vector coefficients

Under the literal definition U=colorSymmetricCube, trace the spatial indices after subtracting the color trace. At a diagonal, put

    t_dc = a_c (10 a_d² - 2s - 4a_c²).
    W_abc,k = sum_l (5U - trace_color U)_abc,(l,l,k).

For each d,c, W contributes t_dc at k=i_c, with the three color placements (d,d,c),(d,c,d),(c,d,d). Multiplicities are retained when d=c. This follows by counting the six terms in U: its spatial trace equals 2(G_ab x_kc + G_ac x_kb + G_bc x_ka); its subsequent color trace equals 2(s x_kc + 2(XG)_kc). Inserting the spatial trace gives three ordered products; they cannot be silently reordered.

Define J2_ab = Σ_i (K_ia K_ib + K_ib K_ia), twice the symmetric spatial trace. For fixed (d,c) and k=i_c set
    L_dc = J2_dd K_kc + 2 J2_dc K_kd,
    R_dc = K_kc J2_dd + 2 K_kd J2_dc,
    D_dc = Σ_i ([K_id,[K_id,K_kc]] + [K_id,[K_ic,K_kd]] + [K_ic,[K_id,K_kd]]).

Expanding the double commutators, using the symmetric color placements, gives four times the source h3Contraction:
    W4 = Σ_dc t_dc (3(L_dc + R_dc) - 2D_dc) w.
    H3(x)s0 = W4 / (2640 √2 √8072064).
The factor 2640=4·2·330, checked against the literal ordered source. The script derives the D matrices from the literal 48×48 skew matrices and the existing CAR bracket; all nine cases give D_dc=128(1+2δ_dc)K_kc. Independent direct evaluation of the full ordered trace at the literal anchor agrees with the reduced expression. This direct check is not used for fitting.

A useful additional simplification: the exact packed computation shows **J2_ab w=960 δ_ab w** (six independent symmetric pairs). Therefore R_dc w=960(1+2δ_dc)K_kc w. Since Σ_d t_dc(1+2δ_dc)=0, the R and D terms disappear in the final trace. One can bind the much shorter source identity

    W4 = 3 Σ_dc t_dc L_dc w.

This follows algebraically from the two identities above, and is checked at all four pilot points. For d=c, L_cc=3 J2_cc K_kc; for d≠c, there is only one other template. Proper simultaneous color and spatial permutations should allow native reuse between the ordered pairs; prove the actual covariance before exploiting it. A native proof of the J2 seed identity or a sparse certificate for the needed combination still has to be built. Do not pay to certify an unnecessarily large ordered H3 word list.

The nine nontrivial cubic coefficients of W4 (no abc term) all lie inside the earlier 226 sectors, independently of the fixture. At (111), t_dc=0 for all d,c, so H3 is zero as an operator on that diagonal, not just a numerical observation. At (100), ||H3 s0||²=5750784/4235, with support 17344; at (123) support 78976. Y/H3 inner at the four tested points is zero; no general claim about every other insertion follows. The generic packed H3 pilot uses dense temporary int64 arrays indexed by 2^24 only as scratch accumulation, scans touched masks, and never stores a full dense operator. This is a bounded Python computation, **not** a measured native Lean cost or a shortcut to the full O5 contraction.

## 3. Joint compression: exactly the same eighteen representatives

Reuse the previous triangle gauge, fermionic reorder signs, active tensor orders, factor permutations and signed scale of each occupation sector. A sector's common operator sign epsilon (the sign reversing all local operators if needed) can be assigned to the base cubic vectors: transform Q and W4 coefficients with an additional epsilon, while leaving w unchanged. A field Y^p acting on a base has overall sign epsilon^(p+d) where d=0 for S, 1 for Phi/H3. Every nonzero mass or y pairing has even total degree including the Y insertion (parity L). Therefore these global signs cancel in the surviving pairings. They must not be dropped for arbitrary odd matrix elements.

For each of the 226 sectors, the joint real tensor array consists of 1 seed vector, 10 cubic Phi coefficient vectors, 9 cubic H3 coefficient vectors. Use the exact *same* factor permutation as the preceding 18-representative certificate. Divide each joint tensor by its old signed seed scale (retain a common rational denominator where needed) and compare to the matching representative. No fit, threshold, additional permutation search or numerical approximation. The joint equality assertion succeeds at every entry:

- exactly 18 joint representatives, dimensions still summing to 23266;
- 95155 nonzero real integer numerator entries across the 20 coefficient arrays;
- no nonreal entries after gauge;
- 16 sectors require rational normalization relative to the earlier integer seed scale; preserve the denominator, not integer rounding.

The receipt stores hashes, denominators, squared scale weights, counts and representative labels. The scripts generate the complete arrays from the four original pinned source blobs and the old gauge algorithm; no giant new data file need be stored. Source reconstruction of the new coefficients is the outstanding native step, not an assumption that the old seed binding alone proves them.

## 4. All mass and one-sided Yukawa records

For fixed diagonal a,b,c, use the raw real/imaginary triangle coordinates (132002 masks), or the 18 joint arrays and the signed local H tensor sum. Evaluate the three vectors w, Q and W4 and their Z-powers, factoring out exact integer gcds to keep intermediate components small. Self-adjointness moves powers between the two vectors; balanced powers never exceed six. For base families f,g and total exponent t (including an extra Z for the y family), the rational normalization is

    8072064 · 2^((t + [f!=S] + [g!=S])/2) · 2640^([f=H3]+[g=H3]).

This exponent is integral precisely in the parity-allowed cases. In the tensor method multiply each normalized numerator Gram by the old sum of squared seed scales divided by the square of the new common representative denominator. Use Python unbounded integers for large inner products and Fraction for all normalization. The first naive raw power run exceeded its int64 *guard* at point 134; no overflow occurred. Dividing out exact gcds fixed it. No numerical quadrature.

At thirteen fit points (123,001,012,011,111,013,112,023,113,122,134,125,114), plus the two excluded holdouts (124,223) and anchor 100, the independent raw and joint tensor evaluations agree on all **448 core Gram values** (28 per point). Both methods share the exact new coefficient vectors; they independently evaluate powers and Gram values, not the source binding. Pair values are assembled from the literal 52 rows (all 16 sections); exact interpolation in elementary Gram monomials verifies full column rank for every needed even degree through sixteen. The invariant shape is a consequence on paper of polynomial homogeneity, spatial and color covariance, and the diagonal theorem (actual color covariance for all three original cores must be bound in Lean). Odd parity vanishes by the existing L result. The frozen record coefficients are read only after the new values are computed.

**Every one of the 272 archived unordered records (136 mass, 136 y) reproduces exactly, including all 696 nonzero rational coefficients (348 in each family).** This covers all 156 currently open ordered mass/y premises, conditional on native binding and global invariant reduction. It does not constitute any new L premises yet. Every record and coefficient is in mixed_moments.json. No tau, beta, nu, t, v or numeric O5 endpoint was recomputed. No physical existence implication.

Negative knowledge: an exact linear combination search of the literal diagonal K words of lengths 1 and 3, restricted to the same sign parity as each coefficient, fails for every one of the ten Phi and nine H3 coefficients. These are small finite word spans, not an impossibility result for higher words. Preserve this so the Assistant does not repeat it. Replacing the entire Phi/H3 contraction by just degree-three diagonal words is not justified.

## 5. Reproduction

Use Python 3.10+ and NumPy >=2.0 with assertions enabled from a checkout of this commit or its source-compatible descendant. Adjacent scripts (relative to repository root) use the earlier moments.py/compress.py decoder and exact old tensor generator. All source inputs checked by blob (the additional polynomial core definition is also pinned by Git blob). Generated NPZ files are temporary inter-script data, not proof receipts; reproduce them in sequence, without pickle. JSON outputs are persistent. The clean repeated coefficient generation produced identical integer arrays; joint, mixed, and failed-word receipts were byte-identical. The Phi receipt was extended to include the subsequent exact octahedral graph check, and the H3 receipt was extended with the trace-cancellation check; all previously reported fields matched unchanged. 

```sh
D=research/zero-modes-20261223/triangle-mixed-20261230
T=$(mktemp -d)
python "$D/phi_probe.py" --root . --save-coefficients "$T/phi.npz" > "$T/phi_probe.json"
python "$D/h3_probe.py" --root . --save-coefficients "$T/h3.npz" > "$T/h3_probe.json"
python "$D/joint_probe.py" --root . --phi-coefficients "$T/phi.npz" --h3-coefficients "$T/h3.npz" --save-representatives "$T/joint.npz" > "$T/joint_probe.json"
python "$D/mixed_moments.py" --root . --phi-coefficients "$T/phi.npz" --h3-coefficients "$T/h3.npz" --joint-representatives "$T/joint.npz" > "$T/mixed_moments.json"
python "$D/relation_probe.py" --root . --phi-coefficients "$T/phi.npz" --h3-coefficients "$T/h3.npz" > "$T/relation_probe.json"
for f in phi_probe h3_probe joint_probe mixed_moments relation_probe; do cmp "$D/$f.json" "$T/$f.json" || exit 1; done
```

## 6. Next bounded assignment

1. Critically check the source Phi ordering and H3 trace algebra, especially the factor 2640 and sign convention; certify the 10+9 cubic source coefficient vectors. For Phi start with the four six-mode local blocks; for H3 use the traced J2 form and color-trace cancellation rather than the old large fixture contraction. Check the actual normalizations with the literal source; a sparse inner-product certificate as in SeedCompare is preferable to scanning 2^24 masks. Reuse symmetry orbits only if cheaper and exactly bound. Measure one coefficient in each family before extending.
2. Bind the joint 18 representative equality with rational scales; use the same tensor-tree kernel code as for S, with balanced powers. Establish full literal mass/y premises N=1 for all section pairs via local polynomial interpolation and the shape theorem. Keep the original archive and parity L lemmas.
3. Do not launch full O5. If native source binding is too expensive, record the measured bottleneck and retain partial proofs.

A promising next analytical direction for other families: at a full-rank diagonal with distinct positive squared singular values, diagonal coordinate derivatives stay in the triangle tensor model. For a row direction i outside the three active axes, derivative in coordinate (i,a) is the action of the (i,i_a) spatial generator divided by a_a via equivariance. For an off-diagonal active coordinate pair (i_d,c),(i_c,d), use the two generators with position increments (a_c,-a_d) for a row rotation and (a_d,-a_c) for a column rotation; invert the two-by-two system when a_c²≠a_d². The derivative in each coordinate is a linear combination of the corresponding fibre generator actions (signs depend on actual upstream inverse convention). This can reduce angular derivative sums to generator contractions. Homogeneous polynomial identities can be transported by covariance and extended from this dense generic locus by continuity. This is a derivation lead, not a new tau/beta theorem. For nu, the Gram-power directions X(XᵀX)^k are diagonal here and only ordinary a,b,c differentiation is needed; for t, reuse the existing commutator/directional Gram relation in [the Ward note](FIXED52_CASIMIR_WARD_REDUCTIONS_2026_12_30.md#4-two-optional-further-reductions-do-not-assume-a-cost-improvement) with Y-shifted fields, which are now much cheaper. First verify actual frozen normalizations and site count before pursuing. No claim about v. The prior triangle analogy remains basis-dependent, not a physical factorization.

## Subsequent derivative work

[All five remaining families](./FIXED52_TRIANGLE_DERIVATIVES_2026_12_30.md) are reconstructed exactly (A+C); the same joint tensors suffice for ν/t/v, and τ/β need local inter-sector bilinear transitions or the preserved sparse evaluation. No native mixed-core binding assumed.
