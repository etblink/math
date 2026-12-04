# AH4-C4 — Minimal marked degree-eight harmonic and weight-24 Shimura correspondence

Date: 2026-12-04 Pacific. Baseline 77f220034c063d129b7e40b0928de23d3d06a91a (AH4-C3). Source Gamma9 blob b9b8192055c70f0d001d7982669b9823c55562ed. Status: internal analytical derivation with executed exact replay. The parity-support mathematics is independent of AH2; identification of the populations as D4+D4 and E8 inherits AH2/AH4-A/B. Independent mathematical review and novelty assessment pending. No new Lean qualification, physical lattice-selection claim, or RH proof.

## 1. A canonical harmonic contrast, without projection

Use the source unsigned XOR labels (1,3,6,2,4,7,5,0) on the first eight coordinates. Let P be the 14 affine planes in F2^3, N the other 56 four-subsets. For a four-subset I define c_I=4 if I is a plane, -1 otherwise. Define the homogeneous polynomial on R9
 H(a)=sum_{|I|=4} c_I product_{i in I} a_i^2.
Every triple is contained in exactly one plane and four nonplanes. Thus sum_{I containing J} c_I=0 for every triple J, and likewise for all subsets J of size <=3 by double counting. The Euclidean Laplacian of H is 2 times the sum over triples J of (sum_{I containing J} c_I) product_{j in J} a_j^2, hence zero. H is nonzero, harmonic of degree eight, independent of a_9, invariant under coordinate signs and affine permutations of the eight labels. Its sphere restriction is the desired marked angular test. Unlike the individual monomial of C3 it requires no subtraction of lower-degree harmonics.

At h=2, each exceptional vector has exactly four odd horizontal entries +/-1, the others zero. For b=a/2, H(b)=4/256 on plane supports and -1/256 on nonplane supports. Hence normalized means are 1/64 and -1/256 respectively, difference 5/256. AH4-C3 proves all polynomials of degree <=7 have identical expectations, so this is a minimal-degree discriminator. This does not assert separation at every height.

## 2. Exact overlap identity and theta collapse

Fix a four-element odd horizontal support S. For j=0..4 put C_j(S)=sum_{I:|I intersect S|=j} c_I. For l=0..3,
 sum_j binom(j,l) C_j(S)=sum_{J subset S, |J|=l} sum_{I containing J} c_I=0.
For l=4 the value is c_S. The triangular binomial equations give C_j(S)=c_S (-1)^(4-j) binom(4,j). This identity is the mechanism that preserves the marked contrast while discarding the scalar support average.

Use q=exp(2 pi i z), D=q d/dq, theta=sum_{n in Z} q^(n^2), E=theta(4z), O=theta-E. For each monomial with overlap j the horizontal theta contribution is (DO)^j (DE)^(4-j) O^(4-j) E^j. Sum by overlap to get precisely c_S W^4, W=(DO)E-O(DE). The ninth coordinate independently contributes E when even or O when odd. Thus for the fixed support the harmonic theta series is c_S F_4 or c_S F_5, where F_4=W^4 E, F_5=W^4 O. Square-index coefficients automatically restrict to even h for F_4 and odd h for F_5.

The Rankin-Cohen bracket W has weight 3 on Gamma0(16), character chi_{-4} (product of two theta multipliers); its constant term at every cusp vanishes by the bracket transformation and derivative of the local constant. Hence W^4 is in S_12(Gamma0(16),trivial). Delta(4z) is in the same space. The exact identity is W^4=16 Delta(4z). Check coefficients through 24, the weight-12 valence/Sturm bound at level 16 (index 24), including constant zero. The executed replay checks all 1025 coefficients n=0..1024. This finite certificate proves equality globally, not just a formal approximation. Equivalently one may derive the identity from classical theta-constant differential formulas; no such extra identity is required.

In particular F_4=16 (Delta theta)(4z), F_5=16 Delta(4z) theta(z)-F_4. These are weight 25/2 cusp forms of level 16 with trivial character in the usual half-integral weight convention. We can compute their lifts from the two smaller-level forms below.

## 3. Exact weight-24 lifts from level four

Put R=Delta(z)theta(z), T=Delta(4z)theta(z), in S_(25/2)(Gamma0(4),1). Both are cuspidal since the Delta factors are cuspidal on Gamma0(4) and theta is holomorphic. The classical Shimura lift Sh_1 lies in S_24(Gamma0(2),1) and has nth coefficient sum_{d|n,d odd} d^11 [q^((n/d)^2)]R (or T). The odd restriction follows from the principal character of the even level. References: https://www.lmfdb.org/knowledge/show/mf.half_integral_weight ; https://www.lmfdb.org/knowledge/show/cmf.sturm_bound ; Shimura lifts of half-integral weight modular forms https://studylib.net/doc/7941654/shimura-lifts-of-half-integral-weight-modular-forms . No use of an unverified proof of RH or of the noncuspidal Shimura extension in this step.

Write A=Delta E4^3, B=Delta^2, with E4=1+240 sum sigma_3(n)q^n. The identities are
 Sh_1 R= A -1664 B -8388608 B(2z);
 Sh_1 T= B -2048 B(2z).
The right sides are weight 24 level 2 cusp forms by product and degeneracy. Level 2 index 3 gives Sturm bound 6. The first six positive coefficients for R are 1,-968,242124,2646080,59214830,-719063904; for T are 0,1,-48,-968,-15040,242124. Constant terms zero. The replay independently computes all coefficients through 32 using square-index theta convolution and the eta-product logarithmic derivative recurrence for Delta, and checks the two identities. Initial exact local linear solve found these expressions; a separate test against a larger level-2 spanning family was not needed for proof. The finite valence bound is the global proof.

At square index h^2, dilation by 4 in a half-integral theta form becomes dilation by 2 in the integral weight lift, since d is odd. Therefore
 Sh_1 F_4=16 (Sh_1 R)(2z),
 Sh_1 F_5=16 [Sh_1 T - (Sh_1 R)(2z)].
These identities are also independently checked through 32. Their sum is 16[B-2048 B(2z)]. All forms lie in the level-one oldspace inside S_24(Gamma0(4)); no genuinely new level-2,4,8 eigenform is needed for this contrast. This does not classify every degree-eight harmonic or every cusp form at these levels.

The two-dimensional space S_24(SL2(Z)) has basis A,B: their leading q and q^2 terms are independent, and the classical weight-24 dimension formula gives dimension 2 (alternatively divide a cusp form by Delta and use dim M_12=2). T_2 has matrix [[696,1],[20736000,384]] in this basis (columns are images, coefficient rule a(2n)+2^23 a(n/2)). First coefficients A=(1,696,162252,12831808), B=(0,1,-48,1080). Hence its distinct eigenvalues are lambda_+=540+12 sqrt(144169), lambda_-=540-12 sqrt(144169). The normalized eigenforms are g_+=A+(lambda_+-696)B, g_-=A+(lambda_--696)B. Since all Hecke operators commute with T_2, its two one-dimensional eigenspaces are simultaneous Hecke eigenspaces. They are level-one normalized newforms, and B=(g_+-g_-)/(24 sqrt(144169)). Both appear with nonzero coefficient. This weight-24 pair is genuinely different from the weight-eight f and weight-twelve Delta numerators already used, not a newly discovered modular eigenform.

## 4. Primitive moments and exact marked height Dirichlet law

For w=4,5 let P_w(h) be the primitive population per fixed support (C1) and
 C_w(h)=sum_{d|h,d odd} mu(d) d^8 [q^((h/d)^2)] F_w.
This is the weighted primitive inversion, since H has degree 8, and since every common divisor is odd and divides h. Let C(h)=C_4(h)+C_5(h), P(h)=P_4(h)+P_5(h), and J(h)=C(h)/h^8. Whenever P(h)>0 the exact normalized angular means are
 mean_D4+D4(H)=4 J(h)/P(h),
 mean_E8(H)=-J(h)/P(h).
Thus difference=5 J(h)/P(h); the means vanish together exactly when C(h)=0. The unnormalized class sums are 56 J(h) and -56 J(h), because populations are 14P and 56P. This is a different observable from the within-fiber J4 of AH4-A, and a population contrast, not individual state reconstruction.

For x=2^(-s), write L_A(u), L_B(u) for the Dirichlet series of the positive coefficients of A,B, continued by their level-one cusp Mellin transforms. In the absolute convergence region the two normalized harmonic series J_w(s)=sum C_w(h) h^(-s-8) are obtained by two divisor inversions: Shimura with d^11, primitive with mu(d)d^8. After the argument shift by 8 their common denominator is zeta_o(s) zeta_o(s-3), zeta_o(u)=(1-2^(-u))zeta(u). Explicitly
 J_4(s)=(x/16)[L_A(s+8)-(1664+32768x)L_B(s+8)]/[zeta_o(s)zeta_o(s-3)];
 J_5(s)=16[-(x/256)L_A(s+8)+(1-(3/2)x+128x^2)L_B(s+8)]/[zeta_o(s)zeta_o(s-3)].
Summing cancels A and simplifies 1-8x:
 J(s)=sum_h J(h) h^(-s)
     =16 L_B(s+8)/[(1-2^(-s)) zeta(s) zeta(s-3)].
Therefore the unnormalized D4+D4 angular incidence series is 896 L_B(s+8)/[(1-2^(-s)) zeta(s) zeta(s-3)], and the E8 series is its negative. This is a marked contrast; the two normalized mean series are NOT given by dividing Dirichlet series, because normalization is pointwise by P(h). The total of the two unnormalized class moments cancels identically. The formulas give meromorphic continuation by classical cusp L-series continuation. L_B is a difference of two eigenform L-functions, not an Euler product. Do not assert noncancellation at zeta zeros, in contrast to the one-eigenform argument in C2. The exact critical-strip pole correspondence for this new contrast remains unproved; RH verification in C0 alone cannot supply numerator nonvanishing or a GRH for these eigenforms.

Deligne bounds for g_± give coefficients of A,B and their finite oldform combinations O_epsilon(h^(23/2+epsilon)). Weighted divisor inversion with powers 8 and 11 therefore gives C_w(h)=O_epsilon(h^(23/2+epsilon)), J(h)=O_epsilon(h^(7/2+epsilon)). By C1, P(h)>>h^7 for sufficiently large h, so the conditional degree-eight mean difference is O_epsilon(h^(-7/2+epsilon)). This is unconditional. The existence of a finite-height discriminator does not establish uniform stable recoverability. The coefficient C(h) can change sign; no assertion of nonvanishing at every populated height. With the external RH dependency as in C0 and standard polynomial strip bounds, the normalized *unnormalized-population* angular sum with smooth compact support satisfies sum J(h) phi(h/X)=O_{phi,eps}(X^(7/2+eps)); this is a consequence of holomorphy to the right of 7/2 and contour shifting, not an assertion about normalized conditional means. The previous source-pinned external theorem is not requalified here.

## 5. Independent replay and next steps

Executed exact JS replay afd9d0523a39ce321315bd2128551d09552f5616, ah4c4_degree8_plane_contrast_replay.js: 1631/1631 assertions. 1025 bracket coefficients (0..1024); 128 lift coefficient comparisons (four identities through h=32); 64 weighted primitive comparisons; 2 Hecke matrix checks; 56 triple cancellations and 350 overlap comparisons; 6 direct population and harmonic aggregate comparisons over 19040 exceptional primitive directions at h<=3. BigInt exact coefficient arithmetic. Delta generated by integer logarithmic derivative recurrence, E4 by divisor sum, even and odd theta by direct coordinate counts. First primitive (P,C): h1 (0,0), h2 (16,16), h3 (256,-768), h4 (1920,-15488), h5 (9216,-240640), h6 (32512,934656), h7 (96768,-15773184), h8 (246784,42337280). Direct shell enumeration uses exact bounded integer arithmetic. The all-height proof uses support design and valence bounds, not empirical extrapolation. No external referee or Lean replay of classical modular theorems.

Disposition: AH4-C4 complete internally for this specific minimal harmonic. It gives a source-marked two-eigenform sector and explicit finite-height contrasts, and preserves the negative information about scalar and low-degree statistics. Recommended next step is an independent audit of AH2 and AH4-A through C4 followed by a source-exact representation-theoretic interface: the Clifford Hopf quadratic map pulls a base harmonic of degree l back to a harmonic polynomial of degree 2l on R16, since grad Q_i.grad Q_j=4||v||^2 delta_ij and Laplacian Q_i=0. This is an explicit chain-rule identity, not identification with the external RH proof's bosonic oscillator space or BFSS CAR module. Determine whether the harmonic representation occurs among actual original gauge-invariant BFSS observables and whether a physical selection of an arithmetic lattice is available; no physical conclusion now. Do not expand all higher harmonics or introduce new Lean gates before deciding whether this bridge is substantive. No main modifications, no Lean or CI dispatch.
