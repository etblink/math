# ART Claim C — Uniform Sobolev rate and growing-time marked Hopf reconstruction

Date 2026-12-04 Pacific. Baseline 360eb5b24a195fc31a7d28a0577bfe4e5a1288b1 (AH5-B). Disposition: CLAIM_C_SOURCE_BOUND_ANALYTICAL_DERIVATION_COMPLETE (internal); strengthens v0.1 candidate and v0.2 qualitative A/B. No new Lean qualification, independent referee review, novelty determination, arbitrary-state rate or full scattering theorem. Arithmetic track remains stopped at AH5-B. All historical RED/green artifacts preserved.

## 1. Precise theorem and inherited premises

Use exactly the original physical SU2 Hamiltonian H, slow K subset L2(R9,C256), h=-Delta/2, parity g(-x)=P_s g(x), identification J_R, corrected lift K_R=J_R^(2) on the punctured smooth compact core, and fixed observable definitions from ART v0.2. No new normalization. Source references: HPCART_QUALITATIVE_THEOREM_V0_2_TRANSFER_AUDIT_2026_12_04.md blob 62771e8b85d08a1d83ccd3ce17b6de05ffb52be2 (commit 8536dcce3b997a61b0e69839449afba23dc7d0df); ART-CHANNEL blob 88c793f99e560ded61d2d1667ae5262248037d9f; v0.1 contract blob 3275786dab05f2e8e5b59b4d3273df6cfcdd3308. Inherit the qualified common natural square, source differential action, smooth gauge gluing, exact coefficient compression and reduced inverse selection audited there. This memo discharges the previously deferred weighted graph envelope and global Duhamel estimates; it does not requalify those premises.

For R>=1 set eta=R^(-3/2), H_R=R²H. For any g in H^(7/2)(R9,C256) intersect K and real tau, there exists a fixed construction-dependent C such that
 ||exp(-i tau H_R)J_Rg - J_R exp(-i tau h)g||
 <= C eta (||g||_{dot H^(3/2)} + |tau| ||g||_{dot H^(7/2)}).
Use homogeneous Fourier norm ||g||_{dot H^a}=|||xi|^a ghat||_2; inhomogeneous membership ensures both finite. This bound holds for each finite tau with C independent of tau and R; it may be uninformative at very large tau. No operator-norm rate on bare L2. The rate O_g,T(R^-3/2) follows for fixed T. No Schwartz decay, spatial moment, or support condition on g. Optimality of Sobolev regularity or power of R is not claimed.

## 2. Reopen exact tube coefficients in dimensionless variables

Use s=r/R>0, z=sqrt(r)Y, e=eta s^(-3/2)=(Rs)^(-3/2); common amplitude C0 R^-3/2 s³, C0=sqrt(2/area S2). The scaled physical norm squared after extracting this amplitude has measure s^8 ds dz du dn times the determinant D_e=det(I2-e²zz^T), divided by 2 with C0 normalization. D_e<=1 on cutoff support. Set ζ=ζ(e²||z||²), smooth equals one through 1/16, zero from 1/4 onward. Use s>=a=R^-1, so e<=1. No assumption of e uniformly small at the inner endpoint.

The exact ART-CHANNEL expression, in the half tube, is
 H_R=s^-2 e^-2 K0 + s^-2 e^-1 V1 + L0+s^-2 V4 + E_R.
L0=-1/2(L²+10L/s)+s^-2 z·∂z -(2s²)^-1 sum (D_i+div e_i)D_i, L=∂s+(z·∂z)/(2s). These horizontal D_i are the intrinsic base/connection derivatives, not the variable e. K0 and V1,V4 are the source fast operators from ART-CHANNEL.

Rewrite exact coefficient errors:
 radial O(s^-1 e² |z|²) on L;
 transverse O(s^-2 e² |z|³) on ∂z;
 angular O(s^-2 e |z|) on up to two horizontal derivatives, including differentiated coefficient and base divergence.
Indeed eta² s^-4=s^-1 e², eta² s^-5=s^-2 e², eta s^-7/2=s^-2 e. Inverses bounded uniformly on ||ez||<=1/2; first horizontal derivatives of the inverse angular block obey the same bound because the connection derivatives of z are linear with smooth bounded coefficients. This is exactly the ART-CHANNEL geometry, no second Jacobian potential. Finite compact sphere charts with smaller subcharts and bounded derivatives suffice; estimates can be taken pointwise in these subcharts without adding derivatives of an artificial partition to the actual operator.

## 3. Explicit uniform profile bounds

Let v be smooth parity-compatible and supported in a<=s<=2b. With common scalar amplitude factored out, the uncut corrected profile has the form
 U0 + e U1 + e² U2,
 U0=C0fast(n,u,z) v(sn),
 U1=C1fast(n,u,z) v(sn),
 U2=C20fast(n,u,z) v(sn)+s sum_j C21fast,j(n,u,z) (∂_j v)(sn).
Here each Cfast is a linear map on the spectator carrier; on finitely many smooth frame charts it and its z and base derivatives of any fixed finite order are bounded by a fixed polynomial in |z| times exp(-c|z|²). This follows directly from F0=I0(s³v), F1=-s^-3/2 K0^-1 Q0 V1 F0, and F2=-s^-1 p(K0) Q0 B_v with p(K0)=(6sqrt2-K0)/16 on levels 2sqrt2,4sqrt2. After factoring s³, the pure second slow derivative terms of L0 F0 are multiples of I0 and killed by Q0, leaving s^-2 v and s^-1 first Cartesian derivatives of v in B_v/s³. Multiplying by eta²/s gives e²(v+s∇v). All remaining s factors are explicit: coefficient maps are independent of s,R; radial derivative of e costs s^-1, and each horizontal derivative of v(sn) costs s∇v. Derivatives of n-to-Cartesian conversion and slow amplitude have bounded sphere coefficients. K0 polynomial inverse on the selected levels preserves finite polynomial-Gaussian profiles with smooth base coefficients, so no differentiability of an unbounded inverse is being assumed.

For k<=2, applying k scaled slow derivatives chosen from sL and horizontal D_i to U0 or U1 is bounded by G(z) sum_{j=0}^k s^j |∇^j v(sn)|; for U2 the same with k+1. Up to two z derivatives cost only a fixed enlargement of G(z). The same estimates hold when differentiating the prefactors s³ or e^m with the common s³ retained and e^m retained, since s∂s e=-(3/2)e. To justify the mixed Cartesian derivative order count, each differentiation of s^j ∂^j v(sn) by s∂s or a horizontal base vector gives a bounded coefficient times s^j ∂^j v or s^(j+1) ∂^(j+1)v. This gives the envelope by induction on k, and includes all mixed radial, spatial and color derivatives. Color derivatives act on the actual finite Fock maps, not on an assumed scalar gauge-fixed profile.

The exact cancellations of ART-CHANNEL remove the e^-2, e^-1 and e^0 terms from the uncut H_R profile against the undressed h v profile. More precisely K0 F0=0, first correction solves sK0F1+s^-1/2 V1F0=0, and B_v+sK0F2=I0(s³ hv). The uncanceled displayed terms, with s³ factored, are s^-2 e V1 U2, (L0+s^-2 V4) applied to s³ e U1 and s³ e² U2 divided by s³. All are bounded by C s^-2 e G(z) sum_{j=0}³ s^j |∇^j v| since e²<=e. The radial and transverse errors use e²<=e; the angular error uses e and the derivative estimates above. Each is bounded by the same envelope. In particular the third derivative has e² before the relaxation to e. Nothing differentiates v four times.

For the cutoff commutator, all derivatives of ζ are supported where |z|>=1/(4e) and ||ez||<=1/2. Scaled radial derivatives sL and horizontal derivatives through order two give bounded polynomial z envelopes independent of R,s (indeed D_i ζ=0); z derivatives likewise, since e<=1. The most singular scaled kinetic coefficient is s^-2 e^-2 from the fast transverse Laplacian. Thus after extracting s³ the commutator is bounded by C s^-2 e^-2 1_{|z|>=1/(4e)} G(z) sum_{j=0}³ s^j |∇^j v|. For any fixed N and polynomial-Gaussian G, its L2_z norm on this region is <=C_N e^N for all 0<e<=1: use 1_{tail} <= (4e|z|)^N and a finite Gaussian moment. Take N=3, absorbing e^-2 into e. No requirement that the inner cutoff radius grow in physical variables, and no nonuniform superpolynomial-in-R assertion. The leading canceled profile is multiplied by the same ζ as J_R h v. Gauge gluing/domain membership uses the inherited ART-WEYL and ART-SOURCE on every such compact annulus, including an R-dependent annulus for each fixed R.

Integrate the profile bounds in the exact norm (D_e<=1) and sum the finite frame chart bounds. Obtain constants independent of R,a,b for support s>=R^-1:
 ||H_R K_R v-J_R h v|| <= C eta sum_{j=0}³ ||s^(-7/2+j) ∇^j v||_2.     (G)
 ||K_R v-J_R v|| <= C eta (||s^-3/2 v||_2+||s^-1/2 ∇v||_2).          (L)
For (L), the e² s∇v term is bounded by e s∇v. These are graph-core estimates, not extensions of K_R to all L2. They supply the missing uniform weighted envelope directly. The prior two-family envelope can be retained with the additional e² factor, but is not needed to prove this claim. C may change line to line and depends only on fixed source, dimension, cutoffs and chosen finite chart bounds; no numerical value computed.

## 4. Fractional Hardy and free orbit control

Use the classical L2 Hardy-Pitt inequality in dimension 9:
 ||s^-alpha f||_2 <= C_alpha ||f||_{dot H^alpha}, 0<=alpha<9/2.
For alpha=0 this is equality. It is the sharp Stein-Weiss/Pitt inequality with Fourier weight power 2alpha<9; see Beckner, Pitt's inequality and the fractional Laplacian, https://arxiv.org/abs/math/0701939 (also the classical Pitt inequality, not restricted to fractional order <1). Apply componentwise to the finite spectator vector and to each Cartesian derivative. By Plancherel,
 sum_{j=0}³ ||s^(-7/2+j) ∇^j g_tau||_2 <= C ||g||_{dot H^(7/2)},
 ||s^-3/2 g_tau||_2+||s^-1/2∇g_tau||_2 <= C ||g||_{dot H^(3/2)},
where g_tau=exp(-i tau h)g. Free evolution preserves homogeneous Sobolev norms and parity. All exponents 7/2-j and 3/2-j used here are nonnegative and strictly below 9/2. Applied to h g_tau in the second inequality, the right side is (up to 1/2) ||g||_{dot H^(7/2)}. This is the key improvement over earlier cutoff estimates based on pointwise Schwartz seminorms.

Take smooth radial κ=χ(s/a) χ_out(s/b) where a=R^-1, χ=0 on [0,1], χ=1 on [2,infinity), χ_out=1 on [0,1], zero on [2,infinity), b>2a. Derivatives through order 3 obey |∇^j κ|<=C_j s^-j on their support, since each differentiated cutoff lies where its argument stays between 1 and 2. Leibniz and the weighted estimates show the right sides of (G),(L) for v=κg_tau are bounded by C eta ||g||_{dot H^(7/2)} and C eta ||g||_{dot H^(3/2)}, uniformly in b,tau,R. Apply (L) also to κ h g_tau with bound C eta ||g||_{dot H^(7/2)}. The inner discarded mass is <= (2a)^(3/2) ||s^-3/2 g_tau|| <= C eta ||g||_{dot H^(3/2)}. The inner commutator [h,κ]g_tau consists of -(∇κ)·∇g_tau -(Delta κ)g_tau/2. Its norm is <=C a^(3/2)(||s^-5/2 ∇g_tau||+||s^-7/2 g_tau||) <= C eta ||g||_{dot H^(7/2)}. These are scale-matched bounds: the loss from two cutoff derivatives exactly leaves a^(7/2-2)=a^(3/2)=eta. Outer discarded mass tends to zero as b->infinity uniformly for |tau|<=T for each fixed T, by compactness of the free L2 orbit. Outer commutator norm <= C(b^-1 ||∇g||+b^-2||g||) tends to zero, uniformly in tau. No weighted decay norm is necessary at infinity.

## 5. Duhamel and extension

First take parity-compatible Schwartz g. For fixed R,b, w(tau)=K_R κ g_tau is a norm-differentiable curve in the physical Hilbert space taking values in D(H_R), with continuous H_R w (fixed compact slow support, smooth free orbit, Gaussian envelopes); differentiation through the source-defined lift gives i∂tau w=K_R κ h g_tau. Its residual decomposes exactly:
 H_R w-i∂tau w
 =(H_R K_R κg_tau-J_R h κg_tau)
 +J_R[h,κ]g_tau +(J_R-K_R)κ h g_tau.
Using (G),(L), Hardy and cutoff bounds yields ||residual||<=C eta ||g||_{dot H^(7/2)}+outer commutator error. Self-adjoint Duhamel, valid also for negative time by reversing limits, gives ||exp(-i tau H_R)w(0)-w(tau)||<=|tau| times this bound. Endpoint replacement w(tau)->J_Rg_tau costs (L) and the discarded mass, since J_R is a contraction. For each fixed R and finite T let b->infinity in the inequality (not asserting convergence of K_R on an arbitrary state); the resulting estimate is precisely section 1, with a constant independent of T. Then density of Schwartz in H^(7/2), parity projection bounded and commuting with h, and contraction of both unitary/identification terms extend to all g in H^(7/2) intersect K. This proof does not assert that the corrected lift of such a g itself is in D(H_R). It also does not require a rate on arbitrary L2.

## 6. Quantitative readout and global conditioning

Let ||g||=1 and B_g=||g||_{dot H^(3/2)}, D_g=||g||_{dot H^(7/2)}. For all s>0 the undressed measure deficit satisfies 1-m_R(s)<= C min(1,(Rs)^-3) by det expansion and Gaussian cutoff. Integrating gives
 d_R(tau)=1-||J_Rg_tau||² <= C eta² B_g²
uniformly for all real tau by Hardy with alpha=3/2. Consequently ||J_Rg||>0, and 1-||J_Rg||<=d_R(0) (or <=sqrt(d_R(0))). Normalize Psi_R(tau) exactly as v0.2. Then
 ||Psi_R(tau)-J_Rg_tau|| <= C eta(B_g+|tau|D_g)+C eta² B_g².
For every fixed bounded readout entry with norm <=1 and exact compression multiplier bounded by one, the difference from its slow expectation is bounded by twice this norm plus d_R(tau). In particular the A_ij, M_i,alpha beta entries and any bounded even angular test F after multiplying by ||F||_infty have errors <=
 epsilon_R(T)=C'[eta(B_g+T D_g)+eta² B_g²]
for |tau|<=T. Fix C' large enough for all these bounds. Matrix operator norms satisfy ||A_R-A||<=9 epsilon_R, ||M_i^R-M_i||<=16 epsilon_R, and e_R=max_i||M_i^R-sum_j A_R,ij gamma_j||<=25 epsilon_R, using source gamma norm 1. These are intentionally conservative finite-dimensional constants.

New observation: the slow A(tau) has a state-specific lower eigenvalue bound for ALL real tau, not only each compact interval. For any nonzero tau use the exact free propagator factorization in unitary Fourier convention:
 g_tau(x)=c_tau |tau|^-9/2 exp(i|x|²/(2tau)) [F(exp(i|y|²/(2tau))g(y))](x/tau),
 |c_tau|=1.
Valid first for Schwartz, then all L2 by unitarity; the phase c_tau is irrelevant. See free propagation/asymptotic velocity formula https://www.math.uni-tuebingen.de/de/forschung/maphy/lehre/ss-2019/quantumtheory/dateien/notes.pdf . The chirped initial vector tends to g in L2 as |tau|->infinity by dominated convergence. Therefore its Fourier transform tends in L2 to ghat; squared norm densities converge in L1 by Cauchy-Schwarz. Since the multiplier n_i n_j is even and invariant under nonzero radial scaling, A(tau) converges at BOTH time infinities to
 A_infty,ij=integral ||ghat(p)||² p_i p_j/|p|² dp.
A_infty is strictly positive definite by the same hyperplane null argument as A(tau). Continuity and positivity for every finite tau plus the positive limit imply m_g=inf_{tau in R} lambda_min A(tau)>0. This requires only nonzero normalized L2 g for the conditioning lemma; no moment assumption. No uniform lower bound over all g, as directional concentration examples in AH5-B illustrate.

For any T with 9 epsilon_R(T)<=m_g/2, the inverse A_R exists throughout |tau|<=T. By the original algebra of v0.2,
 sup_{n,tau} ||Gamma_R(n,tau)-Gamma(n)|| <= (450/m_g) epsilon_R(T).
Hence if epsilon_R(T)<m_g/450 (which also implies the inverse criterion), the straight-line homotopy is gapped with smallest absolute eigenvalue at least 1-450 epsilon_R(T)/m_g. Its positive rank-eight bundle is the original Hopf bundle throughout that interval. This is a sufficient bound, not optimal conditioning.

## 7. Growing-time persistence

For a fixed normalized g in H^(7/2) intersect K, let T_R>=0 be finite for every R with T_R=o(R^(3/2)). Then epsilon_R(T_R)->0 and the convergence of all readouts and reconstructed gamma fields is uniform for |tau|<=T_R, with eventual Hopf bundle identification. For example for any 0<delta<3/2 take T_R=R^(3/2-delta); reconstruction error is O_g(R^-delta) and physical time |t|=R²|tau|<=R^(7/2-delta). For fixed positive small c_g, also take T_R=c_g R^(3/2). Choose c_g so C' c_g D_g<m_g/900, then for all sufficiently large R the above strict gap criterion holds. On this longer window the error need not tend to zero; only the controlled perturbation and bundle conclusion are asserted. Thus a fixed state-dependent multiple of physical time R^(7/2) is admissible for topological persistence, subject to inherited ART premises. This is NOT fixed-R indefinite protection, a state charge, full-space dynamics, a normalizable zero-mode proof, or a physically selected lattice.

## 8. Verification and next steps

Analytical proof only, with explicit weight and derivative ledger; no new numerical simulation or Lean/CI. The exact ART-CHANNEL coefficient/fast level tests and ART-SOURCE/W EYL prerequisites remain inherited, not newly executed. Independent mathematical review must particularly check section 3's all-chart uniform envelope and the source core normalization before publication. No new claim about the externally verified RH theorem is used or needed. Recommend a bounded independent adversarial review of this quantitative theorem, then consolidate v0.3 and decide whether the original ground-state existence track or quantitative ART paper is the next priority. Do not launch new gates solely to label an analytical result GREEN. Main unchanged.
