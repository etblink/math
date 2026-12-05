# AH4-C3 — Type-resolved angular height laws and the minimal degree-eight discriminator

Date 2026-12-04 Pacific. Baseline 10ad64bbc179fd0d07cade171555207e00d341e4 (AH4-C2). Source Gamma9 blob b9b8192055c70f0d001d7982669b9823c55562ed. Internal analytical derivation with executed exact finite replay. Interpretation as the four source lattice types inherits AH2/AH4-A/B (independent proof/novelty audit pending); primitive parity-support statements are independent of AH2. No new Lean qualification, physical lattice-selection claim, or proof of RH. All prior records retained.

## 1. Harmonic parity-support coefficients and Shimura lifts

Let h be positive integral height and a in Z9 with a.a=h^2. Specify a parity support of size w, w in {1,4,5,8,9}. Use E(z)=theta(4z), O(z)=theta(z)-E(z), q=exp(2 pi i z), D=q d/dq. For 1<=w<9 choose an odd coordinate i and even coordinate j. Let R_w^H(h) be the sum of a_i^2-a_j^2 over all (not necessarily primitive) vectors with that support and height. This is independent of the chosen i,j by permutations within parity groups. Its square-index coefficients belong to the series
 F_w=(D(O) E-O D(E)) O^(w-1) E^(8-w).
For w=9 define the contrast to be zero (all coordinates have identical parity).

Both O,E are weight 1/2 theta forms on Gamma0(16) with the same theta multiplier and trivial character (AH4-C1). Their first Rankin–Cohen bracket, up to scalar/sign, is the parenthesized expression. Derivative anomalous terms cancel because weights are equal; the bracket is modular of weight 3 and vanishes at every cusp, since in local cusp coordinates the derivatives of constant terms vanish. Multiplying by the remaining seven theta factors gives F_w in S_(13/2)(16,1). Equivalently it is a parity-coset harmonic theta series for the harmonic polynomial a_i^2-a_j^2. The multiplier in weight 13/2 is consistent with the product of nine theta multipliers and the integral derivative increment 2. No noncuspidal extension of Shimura theory is necessary in this step.

Classical Shimura lift Sh_1 sends this space to S_12(Gamma0(8),1). Its nth coefficient is
 S_w(n)=sum_{d|n, d odd} d^5 R_w^H(n/d).
The odd restriction is the principal character mod 16; the quadratic t=1 factor is trivial and k=6 is even. References: Shimura correspondence https://en.wikipedia.org/wiki/Shimura_correspondence ; explicit formulation in Ono, Shimura sums https://uva.theopenscholar.com/files/ken-ono/files/001.pdf ; Rankin–Cohen brackets https://en.wikipedia.org/wiki/Rankin%E2%80%93Cohen_bracket and https://link.springer.com/article/10.1007/s11139-024-00847-0 .

Write Delta(z)=eta(z)^24=sum tau(n)q^n. Exact identities:
 Sh_1 F_1=2 Delta(z)+48 Delta(2z)+4096 Delta(4z);
 Sh_1 F_4=16 Delta(2z);
 Sh_1 F_5=0;
 Sh_1 F_8=4096 Delta(4z).
Proof: right sides belong to the indicated cusp space by level degeneracy. The index of Gamma0(8) is 12, so the weight-12 Sturm/valence bound is 12. The exact parity theta convolution in the committed replay verifies positive coefficients through 40 (in particular 1..12); constants vanish on both sides. This proves the identities globally. Initial exact rational linear solve with Delta shifts and weight-eight oldform times Eisenstein products suggested the formulas; not used as proof in place of Sturm. See https://www.lmfdb.org/knowledge/show/cmf.sturm_bound and https://www.lmfdb.org/ModularForm/GL2/Q/holomorphic/1/12/ . The zero lift of F_5 implies only that its square-index coefficients vanish (triangular inversion), not that F_5 is zero at all indices.

## 2. Primitive normalized contrast

Let P_w(h) count primitive vectors of the specified support as in AH4-C1. Let D_w(h) sum a_i^2-a_j^2 over the primitive vectors, and D_9=0. Odd common divisors d of a divide h and preserve parity; the polynomial scales by d^2. Thus
 D_w(h)=sum_{d|h, d odd} mu(d)d^2 R_w^H(h/d).
This is a weighted Mobius inversion; using the unweighted scalar inversion here would be wrong.

Define zeta_o(s)=(1-2^(-s)) zeta(s), L_o(Delta,s)=(1+24*2^(-s)+2048*2^(-2s))L(Delta,s), and
 K(s)=L_o(Delta,s)/[zeta_o(s-2) zeta_o(s-5)].
Write k(m) for its coefficients, supported on odd m:
 k(m)=sum_{abc=m} tau(a) mu(b)b^2 mu(c)c^5.
For h=2^e m, m odd, inversion and the four lifts give
 D_1(h)=2k(m) if e=0, otherwise 0;
 D_4(h)=16 tau(2^(e-1)) k(m) if e>=1, otherwise 0;
 D_5(h)=D_9(h)=0;
 D_8(h)=4096 tau(2^(e-2)) k(m) if e>=2, otherwise 0.
The first identity uses the Hecke recurrence tau(2n)=-24 tau(n)-2048 tau(n/2), so Delta+24Delta(2z)+2048Delta(4z) is precisely its odd part. All others follow from ordinary oldform dilation. For example k(3)=252-9-243=0, so every contrast vanishes at height 3 (also at height 6). This exact cancellation does not require RH.

## 3. All five angular tensors

For b=a/h and B(b)=9b_9^2-1, let A,Bclass,D,C,F denote the five type/scale classes of AH4-B: cubic scale h, cubic scale 2h, D8 scale h, D4+D4 scale h, E8 scale 2h respectively. Write N_X(h) for their population and M_X(h)=sum_{b in class X, H(b)=h} B(b). Use Bclass to distinguish the class from the angular test B(b).

For a fixed support with w odd entries, the summed square of one odd coordinate is alpha, of one even coordinate beta, satisfying alpha-beta=D_w and w alpha+(9-w)beta=h^2 P_w. Hence h^2 times the angular sum for that support is (9-w)D_w if coordinate 9 is odd, and -w D_w if coordinate 9 is even. Count supports exactly as in AH4-B (rank-2 weight-four masks are 14 affine planes, rank-4 are the other 56). This yields
 h^2 (M_A,M_Bclass,M_D,M_C,M_F)
 = (8D_1, -8D_1+280D_4+8D_8, -8D_8, -56D_4, -224D_4).
Terms involving D_5,D_9 vanish. Thus all four merged type classes are exactly second-moment isotropic at every odd height (including empty classes in the unnormalized statement); the two cubic scale classes can separately be anisotropic. At every height the sum of the five M values is zero, consistent with full signed-permutation symmetry of the unweighted rational sphere. The conditional E8 and D4+D4 angular means are equal wherever populated, since both population and moment ratios equal 4. At even h with e=1, D8 is isotropic as well, since D_8=0.

Each class is invariant under coordinate sign changes and under a transitive permutation group of its first eight coordinates: XOR translation on the source unsigned labels preserves the weight and rank classes (affine planes vs their complement). Hence all off-diagonal entries vanish and the first eight diagonal entries coincide. Its entire unweighted angular tensor is
 sum_{b in X} b b^T = N_X(h) I_9/9 + M_X(h) diag(-1,-1,-1,-1,-1,-1,-1,-1,8)/72.
The linear moments vanish by sign symmetry. This is distinct from the spinor-shell-weighted measure of AH4-C2. The bounds |tau(n)|<=d(n)n^(11/2) and divisor convolution imply D_w(h)<<_eps h^(11/2+eps), hence M_X(h)<<_eps h^(7/2+eps). Combining with AH4-C1 populations of order h^7 in each allowed parity/scale sector for sufficiently large h gives a normalized degree-two anisotropy O_eps(h^(-7/2+eps)) for each populated type. The cubic scale-h class is allowed only at odd h. Empty or exceptional finite small populations are excluded from normalization. No RH required.

## 4. Exact series and cross-check with AH4-C2

Write x=2^(-s), E_delta(x)=1+6x+128x^2, and
 J(s)=L(Delta,s+2)/[zeta_o(s) zeta_o(s-3)].
Then K(s+2)=E_delta(x) J(s). With M_X(s)=sum_h M_X(h) h^(-s), the five exact series are
 (M_A,M_Bclass,M_D,M_C,M_F)(s)
 = J(s) * (16 E_delta, -16 E_delta+1120x+2048x^2, -2048x^2, -224x, -896x).
Proof: dividing the integer contrast by h^2 shifts the argument by 2; D_4 has factor 16*2^(-(s+2))=4x and D_8 factor 4096*4^(-(s+2))=256x^2 relative to J. Convergence initially Re(s)>8 suffices, then continue meromorphically. The sum is identically zero. Recombining with AH4-A fiber coefficients and extra scale factors x for Bclass,F gives precisely the prior W_B:
 16(1-2x+16x^2)(M_A+x M_Bclass)
 +16x(7+8x)M_D +48x(1+4x)M_C+240x^2 M_F
 =256(1+12x+256x^2) L(Delta,s+2)/[zeta(s)zeta(s-3)].
The polynomial numerator before undoing odd Euler factors is 256(1-x)(1-8x)(1+12x+256x^2). This is a cross-check, not a premise of the lift proof. No additional automorphic numerator is needed for degree two. Under the external RH dependency of AH4-C0, all five series are holomorphic in Re(s)>7/2, with smooth Mellin sums O_{phi,eps}(X^(7/2+eps)) by the established strip bounds. This last consequence depends on the external theorem; the exact series and fixed-height anisotropy bounds do not.

## 5. Stronger information obstruction: minimal degree eight separates E8 and D4+D4

Use the fixed original first-eight XOR labels F2^3. The 14 affine planes are the weight-four rank-two masks (verified exhaustive finite audit); 56 other weight-four masks are rank four. Any three distinct points of F2^3 lie in exactly one affine plane, since their two distinct nonzero difference vectors are linearly independent and determine its affine span. Among all weight-four supports there are five containing a fixed triple. Hence the complementary support family contains four. The inclusion counts for subsets of size j<=3 satisfy F_count=4 C_count (for j=0,1,2,3 the plane counts are 14,7,3,1, and complementary counts 56,28,12,4). By inclusion-exclusion the same ratio holds for every exact odd/even pattern restricted to at most three first-eight coordinates.

At any fixed height, the two lattice types have first-eight odd masks from their respective families of weight four; coordinate 9 can be even (w=4) or odd (w=5). Conditional primitive weighted sums of a polynomial depending on a given set of queried coordinates depend only on the parity pattern on those coordinates, the parity of coordinate 9 if queried, and the total support size. Indeed a permutation of unqueried horizontal coordinates maps any two supports matching these data, preserving squared norm, primitivity and the polynomial. Consequently the normalized expectations for the two types agree for every polynomial of total degree at most 7: monomials with any odd exponent vanish by sign changes; a remaining monomial queries at most three distinct coordinates. In fact the argument works for any finite function of at most three horizontal coordinates and coordinate 9, provided the expectation exists. Both populations are either nonempty together or empty together since N_F=4 N_C. This is a stronger marked nonidentifiability theorem than equality of quadratic tensors.

Degree eight suffices to separate them at height 2. Choose the affine plane I={1,2,3,5} (1-based source coordinates; XOR labels {1,3,6,4}). At h=2 the two families have four odd first-eight entries +/-1, and all other coordinates zero. For p_I(b)=product_{i in I} b_i^2, the value is 1/256 if the support equals I, zero otherwise. There are 16 sign assignments per mask. Therefore
 E_{D4+D4,h=2} p_I=1/(14*256)=1/3584,
 E_{E8,h=2} p_I=0.
As all polynomial expectations through degree 7 coincide, the degree-eight spherical harmonic component of p_I also separates the two populations (harmonic decomposition on S8). Thus eight is the minimal possible total polynomial degree for a discriminator between these two conditional base measures in this fixed source marking, with an explicit witness at h=2. This statement is about angular statistics of populations, not about the earlier within-fiber fourth moment J4, which does distinguish the individual lattice types. It does not say that degree eight distinguishes them at every height or in a physical BFSS state.

## 6. Verification and disposition

Executed exact JS replay commit 18730685bd8f61741c35d26b3dc1023395ce1ff5, ah4c3_type_resolved_harmonic_replay.js: 2180/2180 assertions, 200 lift comparisons, 200 primitive contrast comparisons, 80 sum/paired relations, 20 odd merged relations, 1640 direct population/tensor checks across 297170 primitive directions at heights 1..4, and 40 independently recombined global Delta coefficient checks. Heights through 40 (norms through 1600) by exact BigInt convolution. Direct source classification uses literal unsigned XOR labels and binary rank. Direct shell enumeration uses bounded safe integers and BigInt aggregate matrices. Initial exploratory exact Python linear solve with h<=32 found the Delta formulas; the committed exact JS replay provides the finite Sturm certificate.

Executed separate support-design audit commit 6a6b25af8171167171b85084f2696213602ad44c, ah4c3_support_design_replay.js: 743/743 assertions, covering all 70 weight-four masks, all subsets of size <=3, all exact restrictions on those subsets, and the height-two degree-eight witness. The affine-plane incidence proof supplies the all-height extension, not finite angular extrapolation.

AH4-C3 complete internally at degree two, with a degree-eight information threshold for the exceptional pair. Next AH4-C4 should prioritize the explicit degree-eight harmonic discriminator (not degree four or six for this pair), determine its harmonic projection and corresponding parity-weighted theta/weight-24 Shimura lift; degree 8 on the base gives half-integral weight 25/2, lifted weight 24. Use signed-permutation/exchange controls and consider which components are truly marked versus scalar. Avoid expanding all higher harmonics until this minimal test is understood. AH5 physical lattice selection and continuous-readout obstruction remain open; no formal BFSS oscillator adapter inferred. Main unchanged; no Lean or CI modifications. Independent mathematical review and novelty verification remain pending.
