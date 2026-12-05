# AH4-C2 — Source-marked degree-two base harmonics and the Ramanujan Delta sector

Date: 2026-12-04 Pacific. Baseline 5abbbd261e12afb8d241be22e814976a5c899e73 (AH4-C1). Original Gamma9 blob b9b8192055c70f0d001d7982669b9823c55562ed. Disposition: internal analytical derivation and executed exact replay. The direct spinor harmonic result does not depend on AH2's lattice classification; the resolved-fiber interpretation and weighted quotient in section 5 do. Independent proof/novelty audit pending; no Lean qualification or physical identification.

## 1. Source-exact harmonic pullback

Use v=(u,w) in R^8 direct-sum R^8, n=||v||^2. The pinned symmetric gamma matrices have Gamma_i=[[0,A_i],[A_i^T,0]] for i=1..8, Gamma_9=diag(I,-I), where A_i are signed permutation matrices with distinct unsigned XOR translations (1,3,6,2,4,7,5,0). Put Q_i(v)=v^T Gamma_i v, so Q_i=2u^T A_i w for i<=8 and Q_9=||u||^2-||w||^2. The source Hopf identity sum_i Q_i^2=n^2 holds (AH1 and ART source bridge). Thus b=Q(v)/n belongs to S8.

Trace Gamma_i=0, grad Q_i=2 Gamma_i v and Laplacian Q_i=0. Clifford polarization yields grad Q_i . grad Q_j=4 delta_ij n. Hence
 Laplacian(Q_i Q_j)=8 delta_ij n,
 Laplacian(n^2)=4(16+2)n=72n.
Therefore H_ij(v)=9 Q_i(v)Q_j(v)-delta_ij n^2 is a homogeneous harmonic quartic. In particular, for any traceless symmetric real 9x9 matrix C, p_C(b)=b^T C b is a degree-two spherical harmonic on S8, and n^2 p_C(b(v))=Q(v)^T C Q(v) is harmonic of degree four on R16. This is an explicit polynomial pullback, not an asserted oscillator representation equivalence. It follows directly from the source Clifford relations.

## 2. Complete angular shell moment and symmetry

For n a positive integer let S_n={v in Z16:||v||^2=n}, r16(n)=|S_n|. Define A_4(n)=sum_{S_n} v_1^4, A_22(n)=sum_{S_n} v_1^2 v_2^2 (indices distinct). The signed coordinate permutations of Z16 make these independent of indices and annihilate any monomial with an odd exponent. The sum of each Q_i vanishes: cross-block terms by signs, Q9 by interchange of blocks.

For horizontal i<=8, the eight monomials in Q_i involve distinct pairs of coordinates, so sum Q_i^2=32 A_22. For i!=j<=8, distinct unsigned translations mean there is no shared pair; every monomial in Q_i Q_j contains an odd exponent, giving zero shell sum. For cross terms with Q9, changing u to -u negates Q_i and fixes Q9. Also sum Q9^2=16 A_4-16 A_22, since its sign vector has eight + and eight - and its pairwise sign sum is -8. Finally n^2 r16=16 A_4+240 A_22.

Set T(n)=sum_{S_n} H_99(v)=128(A_4-3 A_22). The exact normalized base second moment is diagonal, with eight horizontal entries r16/9-T/(72 n^2) and ninth entry r16/9+T/(9 n^2). Equivalently
 sum_{S_n} b b^T = (r16/9) I_9 + [T(n)/(72 n^2)] diag(-1,-1,-1,-1,-1,-1,-1,-1,8).
Consequently the entire degree-two sector of any shell is determined by one scalar T(n): for traceless symmetric C,
 sum_{S_n} p_C(b(v)) = C_99 T(n)/(8 n^2).
Every degree-one base harmonic vanishes exactly. For H_99, or B(b)=9b_9^2-1, the moment is T(n)/n^2. The source marking is essential; full Spin(9) invariance of the fixed coordinate lattice has not been established and in fact the n=1 anisotropy forbids it.

## 3. Ramanujan Delta identity

Use q=exp(2 pi i z) and theta(z)=sum_{m in Z}q^(m^2), Delta(z)=q product_{m>=1}(1-q^m)^24=sum tau(n) q^n. The harmonic theta function
 T(z)=sum_{v in Z16} H_99(v) q^(||v||^2)
is a weight-12 cusp form on Gamma0(4) of trivial character: the classical harmonic theta transformation law for the positive definite even Gram matrix 2I_16 (level 4, determinant a square, norm convention Q_lat=||v||^2) and harmonic degree 4. Positive harmonic degree gives cuspidality. References: harmonic theta series and modularity, Nebe https://www.math.rwth-aachen.de/~nebe/papers/waall.pdf (section 2.3); Magma theta modularity https://docs.magma-maths.org/LatticesQuadraticForms/Lattices/theta_modfrm.html ; Sturm bound https://www.lmfdb.org/knowledge/show/cmf.sturm_bound .

The exact identity is
 T(z)=256 [Delta(z)+48 Delta(2z)+4096 Delta(4z)].
Proof: the right side belongs to S_12(Gamma0(4)) by degeneracy maps. Weight 12, level 4 index 6 gives Sturm bound 6. Both sides have constant zero. Direct coordinate convolution computes T(n) for n=1..6: 256,6144,64512,376832,1236480,1548288. The first six coefficients of Delta are 1,-24,252,-1472,4830,-6048, giving the same values. Sturm/valence implies the identity at every coefficient. All coefficients can also be obtained from r8 by
 T(n)=sum_{a+b=n} r8(a) r8(b)[9(a-b)^2-n^2], r8(0)=1.
The replay verifies through n=128 from this independent convolution and the eta product. This is a source-marked specialization of classical harmonic theta theory, not a claim of novelty for the underlying modular identity. Equivalently using the Hecke recurrence tau(2n)=tau(2)tau(n)-2^11 tau(n/2), tau(2)=-24, tau(nonintegral)=0, the even part of Delta equals -24 Delta(2z)-2048 Delta(4z). Therefore
 T(n)=256 (-1)^(n+1) tau(n)
for all n>=1. Here the parity factor is additive-index parity, not a Dirichlet character. The three oldforms in the identity are all from level one; no new weight-12 level-4 eigenform is needed.

## 4. Directional nonidentifiability and convergence

In the n=1 shell all 32 integer unit spinors have b=+/- e9. Thus its scalar count is 32, its normalized axis moment is 32, and each horizontal moment is zero. Exchange the ninth and first base coordinates while holding the test polynomial B(b)=9b9^2-1 fixed: scalar shell counts are invariant under the base relabeling, but the angular moment changes from T(n)/n^2 to -T(n)/(8n^2) for every shell. At n=1 the moment changes from 256 to -32. This is an exact negative control for recovering marked direction from scalar counts alone; it is an active base relabeling, not an assertion that the exchange lifts to an integral automorphism of the original source. A simultaneous passive relabeling of both the test and the source would preserve the measurement.

Deligne's bound |tau(n)|<=d(n)n^(11/2) yields |T(n)|<<_epsilon n^(11/2+epsilon). The classical AH4-B sixteen-square identity implies r16(n)>>n^7 for large n: sigma_7(n)>=n^7, sigma_7(n/2)<=zeta(7)(n/2)^7, the +256 sigma_7(n/4) term is nonnegative and the weight-eight cusp term is O_epsilon(n^(7/2+epsilon)). All finite small shells are nonempty. Thus the shell-normalized directional second moment obeys
 || (1/r16) sum_{S_n} b b^T - I_9/9 ||_op = |T(n)|/(9 n^2 r16(n)) <<_epsilon n^(-7/2+epsilon).
This is an unconditional degree-two angular isotropy rate for the pushforward of the uniform spinor shell measure, NOT for the unweighted primitive rational base measure or any physical BFSS state. The exact sign and magnitude of the anisotropy are controlled by Ramanujan tau. No full angular equidistribution assertion follows from degree two alone.

## 5. Marked global incidence and a distinct cusp family

Define B(b)=9b9^2-1 on the rational Hopf base, and for Re(s)>8 form the weighted marked incidence series
 W_B(s)=sum_{b in S8(Q)} B(b) C_{T_b}(2^(-s)) lambda_b^(-s),
with C_T and lambda as in AH4-A. The boundedness |B|<=8 and AH4-B absolute convergence justify regrouping. This is an angular weighting of the same arithmetic type-height incidence, not a positive measure or the ordinary unweighted height count. Because b(v) is constant on a fiber, exact partition of spinors gives
 zeta(s)zeta(s-3) W_B(s)=sum_{n>=1} T(n) n^(-s-2).
With x=2^(-s), the Delta identity yields
 W_B(s)=256 (1+12x+256x^2) L(Delta,s+2)/[zeta(s)zeta(s-3)].
All powers reflect the normalization by n^2. The unweighted scalar W uses a weight-eight f; the first angular W_B now contains weight-twelve Delta. Its ratio with the odd-height contrast V of AH4-C1 cancels the common zeta denominators (up to explicit dyadic factors); it is new cusp data relative to that scalar family but not an independent RH condition.

The polynomial roots of 1+12x+256x^2 have modulus 1/16, hence their corresponding s lie on Re(s)=4, outside the ordinary critical strip. In 0<Re(s)<1, the completed Delta L-function at s+2 reflects to 10-s (real part 9..10), in its absolutely convergent nonvanishing Euler product half-plane Re>13/2 by Deligne. Gamma factors are nonzero and regular there. Therefore L(Delta,s+2) is nonzero in the critical strip. The denominator zeta(s-3) is also nonzero there, as in AH4-B. Thus W_B has poles at precisely the nontrivial zeta zeros in this strip, with their multiplicities. This adds a different modular numerator to the previously established pole correspondence, not a new proof of RH.

If one accepts the externally verified RH theorem dependency exactly as recorded in AH4-C0, W_B is holomorphic for Re(s)>7/2 (there is no main Eisenstein pole). The same reciprocal-zeta vertical-strip bounds and smooth Mellin contour shift give for its Dirichlet coefficients w_B(n)
 sum_n w_B(n) phi(n/X)=O_{phi,epsilon}(X^(7/2+epsilon))
for smooth compactly supported phi in (0,infinity). This is a marked weighted incidence estimate, not an unweighted angular distribution theorem. Independently, expanding the quotient in its convergence region and using Deligne plus Dirichlet convolution of tau(n)/n^2 with mu and mu(n)n^3 gives the pointwise bound w_B(n)<<_epsilon n^(7/2+epsilon), without RH. The smoothed sum bound is stronger than summing absolute values (which yields X^(9/2+epsilon)). No inference on multiplicity, shifted-line noncancellation, or automorphic GRH.

## 6. Exact executed replay and scope

Commit d9bdd126d1cbd7fd2664c2a891ef68d057d0b72a, ah4c2_marked_harmonic_delta_replay.js. Executed exact integer BigInt arithmetic with bounded safe-number direct enumeration: 256 Delta coefficient/parity comparisons (n=1..128, both formulas), 174,880 norm checks on source Gamma9 spinors at n=1..5, and 460 further shell aggregate checks (5 counts, 45 linear moments, 405 second-moment entries, 5 marked exchanges). Total 175596/175596. Direct spinor counts 32,480,4480,29152,140736. Source matrices generated from the exact signed Pauli word list, not fitted coordinates. For the first shell, sum Q9^2=32 and sum Q_i^2=0 (i<=8), as expected. The finite replay and Sturm argument are complementary. No numerical test of zeta zeros.

Project Lead disposition: first global marked harmonic sector analytically complete. It has rank one in the space of quadratic angular moments; scalar degree zero and marked degree two are not interchangeable. Next AH4-C3: resolve *unweighted* type-specific angular moments at primitive rational height using parity-weighted harmonic nine-square theta series of weight 13/2 and Shimura lifts of weight 12; determine what remains after subtracting the one-axis contrast. A source-exact oscillator connection would require matching representation types, not just the shared term Fock. Keep AH5 physical lattice selection and continuous-readout obstruction open. No main changes, no Lean/CI dispatch, prior records retained.
