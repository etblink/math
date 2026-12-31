# SU(2) separated valley: a two-excitation correction and local norm capture

2026-12-31. Baseline `0132eb435244804afb846def0e10a3c10302f93c`. Analytical (A) and exact finite computation (C), unreviewed. No local Lean execution, gate, or qualification change. No change to the Assistant's source-recovery branch.

This follows [the literal BMN operator dictionary](BMN_LITERAL_OPERATOR_AND_VACUA_2026_12_31.md) and [the odd-concentration estimate](BMN_ODD_CONCENTRATION_2026_12_31.md). Compare OpenAI, [The unique threshold bound state of the SU(N) BFSS model, Sept. 24, 2026](https://github.com/openai/math/tree/main/preprints/The-unique-threshold-bound-state-of-the-SU-N-BFSS-model-September-24-2026), Lemmas 4.2–4.5, Proposition 5.2 and §§6–7. The present calculations specialize the slice and fast correction to scalar blocks at SU(2). In particular they do not rely on any assertion of uniqueness in that paper.

## 1. Exact local slice and the native signs (A)

Write the center color as q=e_2, and let the fast colors A=0,1 span q-perpendicular with J=e_2 cross on that real two-plane. Choose a fixed spatial coordinate e and label the chart with x_e=b_e q after a color rotation, b_e>0. For i≠e write

    x_i=b_i q+t_i/sqrt(h),   t_i in the fast color plane; t_e=0,
    omega=sqrt(2)|b|.

The measure comes from the polar coordinates in x_e and ordinary orthogonal changes in all other color vectors. Using normalized color orbit measure, the slice density is a fixed positive constant times b_e², independent of t. Equivalently the conjugation differential determinant is |det ad(b_e q)| on the fast colors, equal to 2 b_e². The constant is irrelevant once fixed consistently on all labeled charts; the 16 scaled fast coordinates contribute h^(-8). Conjugate to flat db dt measure by multiplying by the positive square root of this density.

For a real unit spinor v, use A_i=gamma_i v, B_ij=-gamma_i gamma_j v and L_i=s_i gamma_i T v as in the previous checkpoint. Define w_A=J e_A/(sqrt(2)b_e); in the normalized Hermitian bracket it satisfies [w_A,b_e q]=e_A, [w_A,b_i q]=(b_i/b_e)e_A, and [w_A,t_i]=-(t_i^A/b_e)q. On gauge-invariant smooth fields the missing fast momenta satisfy (p=-i derivative)

    p_e^A = -sum_{i≠e}(b_i/b_e)p_i^A
            + 1/(sqrt(h)b_e) sum_{i≠e} t_i^A p_{b_i}
            - (i/2) theta^t ad(w_A) theta.

This follows from the full gauge generator p·ad(w_A)x + (i/2)theta^t ad(w_A)theta. The parameters w_A are substituted as coefficients *after* the gauge identity; p does not differentiate them. The actual source generator binding is still a Lean obligation. In particular the slow-fast spin term is (2/b_e)sum_beta theta_beta^A theta_beta^q in theta^t ad(w_A)theta. In SU(2), [fast,fast] is slow, so there is no tp_t term in the remainder.

After density conjugation the full charge is exactly of the following form in the slice:

    D_v(h,m)=sqrt(h) E_v(b) + D_v^s(m) + R_v^0(b) + h^(-1/2) R_v^1(b,m),

where D^s is the abelian nine-dimensional charge using only slow theta, b and p_b, with the same mass weights, and

    E = sum_{i≠e,A} theta^A(A_i-(b_i/b_e)A_e) p_{t_i^A}
        + sqrt(2) sum_{i<j} theta_f(B_ij)·J(b_i t_j-b_j t_i),
    R^0 = sum_{i<j} theta_s(B_ij) [t_i,t_j]_q
          - (i/b_e) sum_{A,beta} theta^A(A_e) theta_beta^A theta_beta^q
          + (i/b_e) theta_s(A_e),
    R^1 = (1/b_e) sum_{i≠e,A} theta^A(A_e) t_i^A p_{b_i}
          + m sum_i theta_f(L_i)·t_i.

Here theta_s(w)=theta^q(w). The last term of R^0 is the density term: p_{b_e} becomes p_{b_e}+i/b_e. Formulae are in the full graded Clifford algebra, so slow and fast odd factors anticommute. The order of the factors in the spin term matters. The missing gauge derivative has no density correction to p_{b_i} for i≠e. These explicit expressions follow by substitution in the original charge and remain analytical until bound to the actual source domains and generators.

## 2. Neutral fast line and its phase (A+C)

For each fast color, the linear map t -> y=P_b t is the orthogonal projection from the e-coordinate hyperplane onto b-perpendicular in spatial space. It is invertible when b_e≠0, with absolute determinant |b_e|/|b|. The two-color determinant is b_e²/|b|². The kinetic expression in E becomes the Euclidean fast momentum in y, because the missing e-component of a vector perpendicular to b is determined by the other eight components. The bracket is unchanged since b wedge t=b wedge y. This change of coordinates uses the positive determinant square root.

At an anchor b parallel to axis 8 with b_8>0, the fast charge takes the particularly simple form

    E = sum_{i<8,A} theta^A(gamma_i v) p_{y_i^A}
          + omega sum_{i<8} theta_f(gamma_i gamma_8 v)·J y_i.

Write s=v^t gamma_8 v. Direct CAR expansion gives

    E² = (p_y²+omega²|y|²)/2
         + omega s p_y·J y
         + (i omega/2) theta_f^t [J tensor (s I-gamma_8)] theta_f.

The Gram and differentiated matrix identities underlying this square are checked on all 136 polarized spin vectors in the script, using the literal gamma tables. On neutral states the orbital and spin terms proportional to s cancel by the central-color gauge identity. In particular

    E² = omega (N_boson + N_fermion)

on the neutral space, counting excitations above the fast supersymmetric oscillator vacuum. The same square holds in every direction by proper rotations (all unit spinors are covered). The bosonic part has 16 oscillator coordinates, with ground energy 8 omega. The fast fermion complex modes are defined by a_alpha=(theta_alpha^0+i theta_alpha^1)/sqrt(2), with {a,a†}=1. In this color polarization the Yukawa term at b is omega a† gamma(b/|b|) a, since the gamma trace vanishes. Here theta normalized to square 1/2 gives i theta^0 theta^1=n-1/2. Thus the filled eigenspace of gamma(b/|b|) with eigenvalue -1, dimension eight, gives its unique ground line at -8 omega. It is neutral: the color generator counts the 16 modes relative to half filling. This state is even. The first possible positive squared-charge level is at least omega; we do not need to determine whether every level occurs in the neutral space. The oscillator number decomposition and a Schwartz core give the ordinary closed oscillator realization; no general perturbation of a noncommuting internal block is required here.

A normalized section chi_b of the even kernel is a real Gaussian times the unit exterior volume of the real negative-eigenspace of gamma(b/|b|). Orient that rank-eight real bundle on S^8: the determinant line is orientable since S^8 is simply connected. A real smooth unit oriented section exists, and its Berry form is zero by differentiation of its real norm. The spin-group action on it agrees with its natural transport, since the connected group preserves orientation; a sign is a continuous discrete-valued function and hence constant. In the chart coordinates the Gaussian factor is explicitly

    (|b_e|/|b|) (omega/pi)^4 exp(-omega|P_b t|²/2)

(the projection is applied to each fast color).

The Weyl reflection of colors is a rotation through pi about color 0: fast color 1 and slow color q change sign. In normalized Clifford labels Gamma=sqrt(2)theta its pure bivector lift is the product over alpha of Gamma_(alpha,1) Gamma_(alpha,2), up to reversing all sixteen bivector signs, an immaterial change. The native gauge generator equality must be used to bind this to the actual unitary. Reordering into fast and slow volumes has sign +1 (120 swaps). The fast factor sends the filled-high-eight wedge at +axis 8 to the filled-low-eight wedge at -axis 8 with phase +1. That is exactly the orientation obtained by rotating spatially through pi in plane (7,8): gamma_7 gamma_8 maps the high eight to minus the low eight, determinant +1. The signs extend over S^8 by continuity. The slow factor is its Clifford volume; the matching Pfaffian of T on the slow sixteen axes is +1, so this volume is the slow occupation parity. The full native parity factors into the fast color-complex parity and slow T-polarized parity with positive sign (checked against the literal paired labels). Hence the normalized fast line times the even slow mass vacuum is Weyl invariant under b -> -b. No independent assumption of a Weyl character is needed. The finite checks include the sign of the half-turn, the Fock occupation phase and a missing-factor control.

## 3. Main simplification: the correction is entirely at level two (A)

Let P project onto chi_b on the fast neutral space, tensored with the slow fibre. For a smooth compactly supported slow test f in the interior of a fixed separated chart,

    D_v(h,m)(chi f) = chi D_v^s(m) f + A(b)f + h^(-1/2) R_v^1(chi f),
    A(b)f = -i sum_i theta_s(A_i) (∂_{b_i}chi) f + R_v^0 chi f.

The displayed A is a pointwise oscillator-vector map on the slow fibre. We now show more than P A=0. Let N be the total oscillator excitation operator above the fast vacuum at b. Then

    N A(b) = 2 A(b).

For the derivative of the real unit Gaussian, differentiation of its quadratic exponent and scalar factor gives a polynomial of degree at most two multiplying the Gaussian. It is even in the fast bosons, and its overlap with the Gaussian vanishes by reality and normalization, so it has bosonic level two only. Differentiating the normalized oriented fermionic exterior volume replaces at most one occupied vector by an unoccupied one. The determinant-line component vanishes by reality and normalization. The derivative therefore has one particle-hole pair, i.e. fermionic excitation number two. This also works for varying y=P_b t in the fixed chart, as the normalized Gaussian remains of positive real quadratic form.

The bracket term of R^0 acts by quadratic multiplication with zero centered Gaussian expectation: its two color factors are antisymmetric, and the Gaussian covariance is spatial symmetric times the color identity. Hence it also has bosonic level two. Finally, the orbit-spin term applies two same-color fast theta operators to the fast ground state. Their vacuum contraction for each single fast color is exactly (1/2)delta_{alpha,beta} (the other, imaginary part has off-diagonal color). Summing over two colors gives -(i/b_e)theta_s(A_e) and cancels the density term precisely. The remaining two-fast-operator action creates at most two excitations and has zero vacuum component; it is even, so it lies entirely at fermionic level two. These are all terms. Graded signs do not change the excitation count.

Thus the required perpendicular component is A itself. By the neutral fast square,

    E² A = 2 omega A.
    W(b) := E_v(b) A(b)/(2 omega)
    E W = A.

The corrected lift for fixed f is simply

    I_h f = chi f - h^(-1/2) W f.

The leading fast output of the correction cancels A exactly. There is no need to construct a general reduced resolvent or to prove regularity of an inverse at noncommuting b. E is a linear first-order oscillator with smooth coefficients; A and W are smooth Gaussian-polynomial finite-fermion vectors. On compact separated charts all required oscillator moments of their derivatives are bounded. The correction is even as a map from the slow grade to the full grade because A and E are odd. All terms therefore satisfy

    ||I_h f-chi f|| = O(h^(-1/2)),
    ||D_v(h,m) I_h f - chi D_v^s(m) f|| = O(h^(-1/2)).

The second constant is permitted to depend on the compact support, f and fixed m. Expand the exact slice charge: errors are h^(-1/2)R^1 chi f, -h^(-1/2)(D^s+R^0)W f, and -h^(-1)R^1 W f. They are all Gaussian-polynomial moments of fixed finite order. Multiplication by a smooth physical fast cutoff around the commuting locus, if required, gives negligible tail and commutator errors (faster than any power of h on a fixed separated chart). Smooth extension by zero at the slow cutoff is legitimate. This proves the asserted local lift in the analytical slice model. The actual graph-domain and equivariance bindings remain native tasks.

**Negative check:** the uncorrected product cannot be substituted for this lift. At b parallel to e=8 the radial derivative of the normalized Gaussian is (4-omega|t|²/2)/|b| times the Gaussian, with squared norm 2/|b|². The slow Majorana theta_s(A_e) has squared norm multiplier 1/2. This part of A therefore has squared norm ||f||²/|b|² at the anchor. Its centered diagonal quadratic polynomial is orthogonal to every off-diagonal bracket polynomial and to the terms which only excite fast fermions. Thus it alone gives that lower bound on the order-one output of the uncorrected product. The exact Gaussian moments in the receipt check the constant. A correction of small state norm really is required.

## 4. From local tests to the one separated trial (A; overlap binding remains)

The quotient of nonzero commuting configurations modulo color rotations is (R^9 minus zero)/{±1}. Cover it by the coordinate-axis charts with |b_e| bounded below on compact annuli (one of nine magnitudes is at least |b|/3). The slow/fast splitting on overlaps is canonical to leading order:

- For a point in chart e with bounded scaled t, alignment of x_{e'} changes the color frame by O(h^(-1/2)) and b by O(h^(-1)) on compact overlaps after choosing a common sign. The new fast coordinate to leading order is t'_i=t_i-(b_i/b_{e'})t_{e'}. Thus P_b t'=P_b t. Color spin action tends to identity, or the checked Weyl action when switching signs.
- Dividing the chart Gaussian by the physical density square root yields a scalar proportional to h^4/|b| times the common perpendicular Gaussian. The factor |b_e| cancels. This is the required positive common normalization. Integration over a labeled b hemisphere uses the quotient measure; on the full double cover use half that measure.

These expansions follow from x_{e'}=b_{e'}q+t_{e'}/sqrt(h) and projecting along its normalized direction. For bounded t the expansions are uniform on compact overlaps. Gaussian and polynomial moments control the complementary tails. Consequently the leading lifts of compactly supported smooth tests on overlapping charts have Gram limits given by their slow inner products (after the stated sign and measure conventions); the O(h^(-1/2)) corrections do not change them. This is an analytic overlap argument requiring a precise change-of-variables proof in Lean.

Use a smooth even partition of unity on a compact center annulus. Apply the construction to each partition times f and sum the lifts. The leading charge outputs glue to D^s f because the derivative-of-partition terms sum to zero. The leading normalization and Weyl signs above give convergence of the norm and Gram matrix. The same argument identifies the leading limits after block rotations, since they carry a chart to another admissible chart and act on the fast normalized ground line without a phase.

For m>0 the slow abelian averaged charge has the oscillator with bosonic frequencies 2m (3) and m (6), energy floor 6m; the eight slow T fermion pairs contribute -6m, so the unique ground is the even T vacuum times the normalized bosonic Gaussian
exp(-m sum_i |s_i|b_i²/2). It is invariant under the fixing torus and Weyl reflection. Its average charge norm is zero, hence each individual charge kills it. Approximate this slow ground by smooth even cutoffs outside |b|≤epsilon and inside a large radius M. Its D^s output is a cutoff commutator: the squared error at the inner cutoff is O(epsilon^7) in nine dimensions, and the outer cutoff error tends to zero by Gaussian decay. Use the finitely many local lifts for each fixed cutoff. For the fixed spinor u, project onto the connected fixing torus G; it commutes with D_u by the previous checkpoint. For every fixed rotation of the torus the leading Gram limit is the same invariant slow function, so averaging retains the leading norm (dominated convergence since the rotation group is compact and unitary). The projected charge norm cannot increase.

A diagonal choice of cutoffs gives one normalized even gauge- and G-invariant test w_h with ||D_u(h,m)w_h|| ->0. At any fixed cutoff its leading support is separated from b=0. Choose h-thresholds large enough at each cutoff so that the test is also asymptotically orthogonal to the cutoff dilates of any fixed finite list of massless zero modes, as in Lemma 7.5 of the paper. This produces the separated line needed in the dimension comparison, conditional on the global chart/gluing and domain bindings. The formula allows a fixed finite cutoff to remain in place while all constants are estimated; no claim of a rate uniform over the diagonal cutoff sequence.

## 5. Local annular norm capture without any internal-block induction (A)

Suppose h_j -> infinity and there is a bounded odd sequence with selected massive charge norms tending to zero on the gauge- and G-invariant graph. Subject to the core coercivity and domain bindings of the previous checkpoint, the averaged massive forms tend to zero. Localize by a smooth gauge-invariant multiplier inside a fixed separated chart, compact in physical x. This need not preserve G: the averaged charge form of the localized state is still bounded by the product rule applied to all sixteen charges. Write psi_h for its flat-measure slice pullback, with slow support compact and b_e bounded away from zero.

On the fixed physical support the linear Yukawa term is bounded by C(h+m). The scalar potential bound of the previous checkpoint then gives ||grad Psi_h||=O(sqrt(h)), ||[x_i,x_j]Psi_h||=O(1/sqrt(h)). Transfer tangential derivatives through the slice measure (the positive smooth density and its inverse have bounded derivatives there) and use [x_e,x_i]=sqrt(2)b_e J t_i/sqrt(h). Obtain the raw bounds

    ||psi_h|| + ||p_b psi_h||/sqrt(h) + ||p_t psi_h|| + ||t psi_h|| ≤ C.

This matches (4.6) without any internal variables. In particular, the localized norm away from the commuting locus vanishes. The following proof isolates what is needed on the chart.

First, use a smooth fast cutoff rho_L=1 for |t|≤L, zero beyond 2L. The discarded norm is O(1/L) by the t moment. With L fixed, the raw estimates and the exact remainder show

    limsup_{h→infinity} ||(E + h^(-1/2)D^s)(rho_L psi_h)|| ≤ C/L.

Indeed D_v psi_h/sqrt(h) tends to zero; R^0/sqrt(h) is bounded by O_L(h^(-1/2)), since no tp_t term remains; R^1/h has a t p_b contribution O_L(h^(-1/2)) and a bounded fast mass term. The scaled charge commutator with rho_L has bound C/L from the fast derivative. Terms involving slow derivatives of this fixed t cutoff are zero. The odd fast and slow Clifford symbols anticommute, so in the square of E+h^(-1/2)D^s the mixed derivative terms cancel except for the slow derivative of E's coefficients. This remaining anticommutator is a first-order fast operator with coefficients bounded on the slow compact set, linear in p_t,t; its expectation on rho_L psi_h is O_L(1), by the raw estimates. Dividing by sqrt(h) makes it vanish. Dropping the nonnegative slow square gives a limsup bound C/L for the norm of E rho_L psi_h. The neutral oscillator gap yields

    limsup ||(1-P)rho_L psi_h|| ≤ C'/L.

Add the discarded norm and let L -> infinity. Hence ||(1-P)psi_h|| ->0. This is a norm estimate, not weak convergence alone.

Second, write c_h(b)=<chi_b,psi_h(b)> in the slow fibre. Project the original equation against chi. P E=0. The zero-order part R^0 moves onto the Gaussian-polynomial bra, and R^1's t p_b term is bounded by ||p_b psi_h||/sqrt(h). The slow derivative of the normalized smooth bra is bounded on the slow support. Thus ||D^s c_h||≤C. The slow charge has a constant Clifford derivative symbol with squared norm (1/2)|p|²; since its mass multiplier is bounded on the support this gives ||grad_b c_h||≤C'. Rellich (or CELL1 compact-support compactness) now gives a strongly convergent subsequence in L² of the slow variables. Combining this with the fast leakage just proved captures all the localized norm on the proper scalar stratum.

Third, test the limiting charge equation using the corrected local lifts I_h f above. Symmetry of D_v on the core and their norm-convergent charge outputs imply the distributional slow equation wherever the localization is identically one. In this argument use the original nearly-null sequence paired with the lift supported in the chart; the commutator of the localizing multiplier must not be discarded when it varies on the test support. Patching compact charts and extracting subsequences gives a slow L² profile off zero, with the same odd parity and G invariance (via the overlap identification). The singular point at zero is removable from the distributional slow equation: test against a smooth compactly supported section after cutting off the ball of radius epsilon. Its commutator bound in L² is O(epsilon^(7/2)) in dimension nine, and the candidate profile is L², so the deleted term tends to zero. Use the abelian maximal graph argument and invariant coercivity. The slow oscillator has a unique even zero vector and no odd one, so the odd profile vanishes.

This is a proposed direct scalar-block proof of annular norm capture and profile vanishing. It uses neither smaller-rank kernels nor a general reduced inverse, but it still needs rigorous ambient-slice graph binding and chart overlaps. It gives no uniform bound as the annulus expands or shrinks; those limits require separate estimates.

## 6. Remaining obstruction and reuse

The preceding checkpoint [odd concentration](BMN_ODD_CONCENTRATION_2026_12_31.md) excludes all shrinking-radius losses using the qualified rotation estimate, conditional on its parity and massive-to-massless graph bindings. Section 5 here addresses every fixed separated annulus under the stated hypotheses. Therefore a uniform large-radius tightness estimate (paper Proposition 7.1) is now the principal missing large-h analytic input to the odd gap. The quantum tightness cannot be deduced directly from the classical potential bound because its Yukawa subtraction grows with h. The small-h massive index localization of both normal vacuum lines remains a separate input.

Reuse [CLA6](../claim-a-20261223/CLA6_CONTRACT_2026_12_24.md) for the original gauge-covariant valley fermion conditions and literal first derivative charge estimates; [RIS1](../invariant-spectrum-20261225/RIS1_CONTRACT_2026_12_26.md) for the original frozen lowest-level filters, gauge/rotation covariance and coordinate geometry. Their original trials were designed for massless spectral inclusion; they do not by themselves provide the massive corrected lift or identify its effective slow oscillator. In the new route the correction needs at most the fixed level-two oscillator subspace. [CELL1](../colour-cell-20261223/CELL1_CONTRACT_2026_12_23.md) supplies weighted compactness. No generated FIXED52 data are needed for these reductions.

Next investigate large-radius tightness under h -> infinity by the rescaling to a fixed annulus and growing mass, using the same local oscillator projection. Do not dispatch a gate.

## 7. Exact receipt

The script imports the previously pinned literal gamma parsing helper and refuses a changed helper blob. It verifies the native coefficient identity in the anchor fast square for every basis spinor and sum of two basis spinors, the orientations and phases of the Weyl action, the grading factors and the nonzero radial Gaussian derivative norm. These are integer/rational checks; the excitation and domain arguments are analytical.

From a checkout containing the pinned sources:

    python research/zero-modes-20261223/check_bmn_separated.py . --output /tmp/bmn-separated.json
    cmp /tmp/bmn-separated.json research/zero-modes-20261223/bmn_separated_receipt.json

Two executions produce byte-identical receipts. No finite Fock array beyond bit masks, no floating point, no Lean run.
