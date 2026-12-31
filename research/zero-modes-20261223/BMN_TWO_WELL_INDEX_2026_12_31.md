# SU(2) BMN index: two-well localization using the averaged charge form

2026-12-31 (Pacific). Baseline 80135bac8a5ea55eae2b898961332f6ef9a74032. Analytical (A), unreviewed; relies on the previous analytical literal operator, covariance, parity and closed-graph bindings. No new Lean theorem, gate, qualification or physical claim. The Assistant's source-first replay is separate.

This completes the proposed small-positive-coupling index argument, not a proof at h=0. It specializes the strategy of §3 of [The unique threshold bound state of the SU(N) BFSS model, September 24, 2026](https://github.com/openai/math/tree/main/preprints/The-unique-threshold-bound-state-of-the-SU-N-BFSS-model-September-24-2026), as identified in our previous reading. A fresh web search and direct reopen did not retrieve the paper in this session; the argument here is self-contained given the explicitly named preceding inputs, not a fresh review of Proposition 3.1 or a priority claim.

## 1. Statement and donors

Use the notation and signs of [BMN_LITERAL_OPERATOR_AND_VACUA](BMN_LITERAL_OPERATOR_AND_VACUA_2026_12_31.md). Fix m=1. On the gauge- and connected fixing-torus-G-invariant Hilbert space let D_h be the selected self-adjoint charge D_u(h,1), with native grading Pi and even-to-odd part D_h^+. Use the averaged form q_h=(1/16) sum_v ||D_v(h,1)f||² over an orthonormal real spinor basis. The desired analytical consequences are

    for all sufficiently small h>0:
        dim ker(D_h|even)=2, dim ker(D_h|odd)=0;
    for all h>0:
        ind D_h^+ = 2.

These claims use the following exact inputs from the previous checkpoint, not additional suppositions about the massless spectrum:

- The common-core average-square formula, gauge and Spin(3) x Spin(6) covariance, grading compatibility, and chosen-spinor coercivity on the G-fixed space. For a unit u, Cauchy–Schwarz also gives the reverse comparison:

      (2/3) q_h(f) <= ||D_h f||² <= 16 q_h(f).

  The upper inequality does not require G invariance. The factor 16 is sufficient; no equality of single-charge and averaged forms in the massive setting is assumed.
- The massive common graph at every positive h, compact graph embedding and norm-resolvent continuity on compact positive-h intervals (§6 of the literal dictionary). Reuse CELL1 weighted compactness; no assumption of norm-resolvent convergence to h=0.
- The explicit scalar potential, compact nonzero vacuum orbit, normal Hessians, fermion mass matrices, parity and ground-line invariance from §§3–5 of the literal dictionary. The previous exact script checks the literal gamma signs, Pfaffian and C48 identities; it does not certify differential-operator statements. The actual group actions, including the adjoint-center action on Fock space, must agree with those in that calculation.

The new ingredient is an exhaustion argument using only the averaged Hamiltonian form and elementary polar coordinates. In particular no separate small-h effective selected-charge operator needs to be constructed.

## 2. Rescale the two wells to fixed locations

Set y=h x and use the unitary transform f(x)->h^(-27/2) f(y/h). The averaged form becomes

    Q_h(F) = (h²/2)||grad_y F||²
              + h^(-2) integral U(y)||F(y)||²
              + integral <F,W(y)F>,

where U=U_(1,1) is the exact scalar potential and W is the Hermitian Yukawa plus mass matrix at (1,1). In particular W(y) is affine linear and ||W(y)||<=C(1+|y|). The identity is invoked on the gauge-invariant core, not on arbitrary gauge-noncovariant fields. Rotation and gauge actions and parity are unaffected by dilation.

Write y=(X,Z), X the first three spatial columns as a 3x3 real matrix, Z the remaining six as a 3x6 matrix. The zero set is

    M_0={0},  M_1={ (sqrt(2) O, 0): O in SO(3) }.

By the previous scalar bound, U(y)>=|y|²/4 for |y|²>=432. At each well, the Hessian is uniformly positive in the normal directions. Explicit normal oscillator frequencies (m=1) and fermion energies are:

| Well | Normal real dimension | Bosonic frequencies | Bosonic floor | Fermion minimum | Native grade |
| --- | ---: | --- | ---: | ---: | --- |
| M_0 | 27 | 2 (9), 1 (18) | 18 | -18 | even |
| M_1 | 24 | 2 (1), 4 (5), 3 (18) | 38 | -38 | even |

The fermion canonical-pair excitation frequencies are 3/2 at M_0 and 7/2 (16), 5/2 (8) at M_1; a fermion excitation increases the energy by that pair's frequency. Hence the ordinary flat normal Hamiltonians A_i have one normalized zero vector e_i, and their first positive energy is at least 1 (one may use this common lower bound instead of the sharp gaps). In the nonzero case the parity follows by changing the occupation of eight complex modes relative to the positively oriented T vacuum. This is an equality of averaged normal Hamiltonians, not a claim that each selected charge is a separate harmonic oscillator in these coordinates.

## 3. The explicit global tube around the nonzero well

For X close to sqrt(2)SO(3), det X>0. Its right polar decomposition gives smooth unique coordinates

    O = X (X^t X)^(-1/2) in SO(3),
    S = (X^t X)^(1/2) - sqrt(2) I symmetric,
    Z' = O^t Z,
    Phi(O,n)=( O(sqrt(2) I+S), O Z' ),
    n=(S,Z') in Sym(3) direct sum R^(3x6).

Give Sym(3) the Frobenius norm (off-diagonal basis vectors divided by sqrt(2)); thus n has precisely 24 orthonormal real components. On a sufficiently small fixed |n|-ball Phi is a diffeomorphism onto a tube of the whole orbit. At n=0, the orbit tangents sqrt(2)O A, A skew, are orthogonal to O S and to O Z'. The normal metric is the identity there. The metric g(O,n) and its inverse are smooth, so on |n|<=2 delta,

    (1-C delta) g(O,0)^(-1) <= g(O,n)^(-1)
                              <= (1+C delta) g(O,0)^(-1)

as quadratic forms in covectors, for small delta, uniformly over compact SO(3). This uses the full metric; ignoring off-diagonal inverse metric terms without such a comparison would not justify the kinetic bound.

The Euclidean volume is J(n) dO dn for normalized Haar measure dO and a smooth positive J independent of O by color invariance. J and its inverse and first derivatives are bounded on a fixed small ball. Let U_c(O) be the fermion action of the color rotation. Gauge-invariant fields in the tube have the form

    F(Phi(O,n))=U_c(O) psi(n).

The orientation convention here means covariance F(Ox)=U_c(O)F(x); an inverse in the definition of the action has to be accounted for when binding to the source. The SU(2) central element, acting trivially on adjoint coordinates, acts trivially on this Fock representation: the 2pi color loop is the product of 16 elementary spin lifts, whose signs multiply to +1. Bind that observation to the source action rather than assuming a lift of SO(3) arbitrarily. Consequently there is only one normal coefficient psi, not an independent function of O for each gauge orbit. A small-h rank bound on ungauged fields would not follow by this argument.

Working on the gauge-invariant tube core, replace psi by J^(1/2)psi to obtain flat dn norm. In the kinetic form a derivative of psi is transformed into a derivative of this flat vector minus (1/2)grad log J times the flat vector. The bounded logarithmic derivative and the estimate 2ab<=epsilon a²+epsilon^(-1)b² give, using epsilon=delta and the metric comparison, the lower kinetic bound

    (1-C delta)(h²/2)||grad_n(J^(1/2)psi)||²
        - C h²/delta ||J^(1/2)psi||².

All orbit derivative terms can be dropped for this lower bound, after the metric comparison. For upper bounds on smooth test fields of the displayed equivariant form, those terms are bounded by C h²||psi||², since the color representation is finite dimensional and the inverse orbit metric at n=0 is fixed. The same elementary estimate supplies the matching upper normal derivative coefficient 1+C delta and scalar error C h²/delta.

By covariance, W(Phi(O,n)) is U_c(O) W(Phi(I,n)) U_c(O)^(-1) and the scalar potential has no O dependence. Uniform Taylor expansions give

    U(Phi(I,n)) = (1/2) <n,Omega_1² n> + O(|n|³),
    W(Phi(I,n)) = W_1 + O(|n|).

Here Omega_1 has the frequencies in §2 and W_1=W(sqrt(2)I,0). These expansions follow from the polynomial potential and the affine slice at O=I. At the zero well ordinary y coordinates give the same conclusions with J=1, n=y and Omega_0, W_0. No oblique or singular chart at zero is used.

## 4. A single choice of localization scale

Choose delta=h^(3/4). It lies between the normal oscillator width h in y and a fixed radius. The required three errors vanish simultaneously:

    h²/delta² = h^(1/2),       partition kinetic error;
    delta³/h² = h^(1/4),       scalar Taylor error;
    h²/delta = h^(5/4),        density derivative bound.

Use a partition of three real smooth squared cutoffs chi_0, chi_1, chi_ext with sum of squares one. The first two are one on |y|<=delta and |n|<=delta, respectively, and zero outside the corresponding 2 delta neighborhoods. The neighborhoods are disjoint for small h. For example, use the cosine of a smooth angle rising from zero to pi/2 on [1,2], in the scaled radii |y|/delta and |n|/delta, and use the sine in the transition for the complementary cutoff, equal to one elsewhere. Smoothness at the centers follows from constancy there. All cutoffs are gauge invariant and invariant under the block rotations (the Frobenius normal radius is unchanged by conjugation and orthogonal rotations of the last block). Their gradients have bound C/delta. The usual first-order curvature-free IMS identity for Q_h, proved from the constant Clifford symbol in the preceding [tightness checkpoint](BMN_UNIFORM_TIGHTNESS_2026_12_31.md), gives

    Q_h(F) = sum_i Q_h(chi_i F) - (h²/2) integral sum_i |grad chi_i|² ||F||².

Here the index includes ext, and the negative term is at most C h^(1/2)||F||². The localization preserves gauge and grading. The squared cutoff makes the estimates insensitive to overlap volume.

On the exterior support within a fixed large ball, U >= c delta². In the fixed tubes this follows by positive normal Hessians; on the rest of the compact ball U has a positive minimum since its entire zero set is M_0 union M_1. On large |y|, use U>=|y|²/4 and ||W||<=C(1+|y|). These bounds imply

    Q_h(chi_ext F) >= b_h ||chi_ext F||², b_h -> infinity.

For the bounded part the lower bound is c delta²/h²-C, diverging like h^(-1/2). The large-radius part grows at least as a fixed positive constant times h^(-2) after absorbing the affine W. This is the small-h exterior argument; it is distinct from the earlier large-h uniform tail estimate.

## 5. At most two low-energy directions

For localized fields F_i=chi_i F let T_(i,h) be the isometric normal pullback described in §§2–3, including the J^(1/2) conjugation for i=1, and rescale n=h z with factor h^(d_i/2), where d_i is the normal real dimension. For core fields, extend the compact normal support by zero to the full normal Euclidean space. Set v_i=T_(i,h) F_i. Its norm is exactly ||F_i||. Parity is preserved.

By Taylor's estimate and the lower kinetic comparison in §3, uniformly on these supports,

    Q_h(F_i) >= (1-C delta) <v_i,A_i v_i> - E_h ||v_i||²,
    E_h <= C(delta + delta³/h² + h²/delta) ->0.

Indeed after rescaling the kinetic is the flat kinetic in z, and h^(-2) times the quadratic n-potential is the quadratic z-potential. The latter is nonnegative, so it can also be multiplied by 1-C delta in a lower bound. Since W_i is a fixed bounded finite matrix, moving that factor onto its contribution adds an O(delta)||v_i||² error. No relative smallness of W in h is being assumed.

Define the two bounded linear functionals on the invariant physical space by

    L_(i,h)(F) = <e_i, T_(i,h)(chi_i F)>.

Use the common normal gap bound 1 from §2: A_i>=I-|e_i><e_i|. Combining the two comparisons, exterior bound and IMS identity gives, for some epsilon_h=O(h^(1/4)) tending to zero,

    Q_h(F) >= (1-epsilon_h)||F||²
                    - |L_(0,h)(F)|² - |L_(1,h)(F)|².     (*)

To see the coefficient, first take h small enough that b_h>=1, use (1-C delta) times the normal gap, and absorb the uniform errors. Decreasing the coefficient of ||F||² and increasing the negative coefficients to one preserves the lower bound. This derivation is on the smooth invariant core. Each L is bounded in L² with norm at most one. The inequality passes to the closed selected-charge graph by the common-domain comparison, preserving parity and all form norms.

The inequality is a quantitative rank-two obstruction. On odd fields both L vanish because the e_i are even. On any subspace of dimension at least three a nonzero vector lies in the joint kernel of the two L's, by ordinary linear algebra.

Let P_h project onto the spectrum of D_h² in [0,1/4] on the gauge- and G-fixed space. This is finite rank by compact resolvent. On its range,

    Q_h(F) <= (3/2)||D_h F||² <= (3/8)||F||².

For h sufficiently small, (*) has coefficient 1-epsilon_h>3/8. It follows that rank P_h<=2 and P_h has no odd range. This uses the averaged form to bound the selected-charge spectral subspace; treating the average as the selected square without the coercivity constant would be an error.

## 6. At least two even low-energy directions

The normalized flat normal ground vector e_i(z) is a Gaussian scalar times the unique fermion ground, because the two normal operators have separable bosonic harmonic and constant finite fermion terms. Cut it off smoothly at normal radius |n|<=delta (equal to one for |n|<=delta/2) after inverse rescaling n=h z. Apply the inverse normal transform, at M_1 multiplying by U_c(O) and J(n)^(-1/2). At M_0 simply use the rescaled oscillator vector. These fields extend by zero smoothly and are supported in disjoint tubes.

They are even and gauge invariant. For the zero-well trial the ground line is preserved by the full connected gauge and block spin groups and is trivial as a character, since these groups are compact connected semisimple covers. For the nonzero well use the simultaneous first-three spatial and compensating color action, together with Spin(6) on the last block. This stabilizer's connected covering group is also semisimple and preserves the normal oscillator and its unique ground line, so its character is trivial. Explicitly first-three rotation R sends X to X R^t, with polar factor O R^t and S changed by conjugation R S R^t; the last columns in the frame change by the corresponding R and last-six rotation. The ground equivariance therefore makes the extended field block-rotation invariant, not merely norm invariant. J and the radial cutoff are invariant under the same transformations. The actual spin and gauge group identifications have to be bound to the native source (the prior finite grading calculation alone does not prove this equivariance).

Since delta/h=h^(-1/4)->infinity, Gaussian cutoff losses in norm and ordinary oscillator form vanish faster than any power of h. The upper metric/density estimates of §3, the Taylor error in §5 and the bounded orbit derivatives now give, for the two separately normalized trials w_(i,h),

    ||w_(i,h)||=1, <w_(0,h),w_(1,h)>=0,
    Q_h(w_(i,h))=O(h^(1/4)).

Nonnegativity of Q follows from its charge definition. These are genuine form estimates; the trials need not be in the domain of the square. The selected charge norms satisfy ||D_h w_i||² <=16 Q_h(w_i) ->0. Disjoint closed supports (with a positive distance between the tubes) imply zero cross charge form as well, by locality of the first-order differential operator. Alternatively their Gram bound and Cauchy–Schwarz suffice uniformly on the two-dimensional span.

Thus for all small h the whole two-dimensional even span has Rayleigh quotient ||D_h w||²/||w||²<1/4. If rank P_h<2, that span contains a nonzero vector orthogonal to P_h, whose quotient is at least 1/4 by the spectral theorem. Contradiction. Rank P_h=2. Its entire range is even, so any positive eigenvalue of D_h² in [0,1/4] is impossible: acting by D_h on an even vector with that eigenvalue would yield a nonzero odd eigenvector at the same eigenvalue. Hence exactly two even zero modes and no odd zero modes for sufficiently small positive coupling. This is stronger than simply asserting that the formal index contributions of the two minima add.

## 7. Transport the index and connect to the large-h argument

The previous common graph estimate gives compact resolvent and norm-resolvent continuity on compact positive-h intervals. To recall the index argument: choose a finite symmetric spectral window (-eta,eta) for each fixed h with endpoints outside the spectrum of D_h. Its spectral projection is norm-continuous for nearby positive h, commutes with Pi and has locally constant even and odd ranks. All nonzero eigenvalues of D_h² in that window have equal even and odd multiplicity by the isomorphism D_h/lambda on the corresponding positive eigenspaces (lambda the positive square root of the eigenvalue). Thus the rank difference in the window is the kernel index, independent of the window. This makes ind D_h^+ locally constant on (0,infinity), hence identically 2. It does not preclude additional paired massive zero modes at intermediate h.

[Uniform tightness](BMN_UNIFORM_TIGHTNESS_2026_12_31.md), [odd nonconcentration](BMN_ODD_CONCENTRATION_2026_12_31.md), and [separated norm capture](BMN_SEPARATED_LEVEL_TWO_2026_12_31.md) together give the proposed large-h odd gap, conditional on their stated bindings. Once those hold, the index fixes the large-h massive kernel dimension to two and the gap on its complement follows by spectral pairing. The separated corrected trial and two hypothetical orthonormal massless zero modes give three nearly orthonormal even trials with vanishing massive charge norms, contradicting rank two, exactly as in the odd nonconcentration record. The [unconditional local FIXED52 existence theorem](FIXED52_LOCAL_EXISTENCE_2026_12_31.md) is a separate lower-bound route.

Consequently the mathematical structure of the SU(2) uniqueness route is now laid out at A level; **dim ker H0=1 is not established in native Lean or qualified**. In particular do not infer the dimension from the massive index alone, or from the fact that there are two classical vacua. The massless limit has a separated escaping line and requires the actual projection/norm argument. No physical conclusion or general-rank proof is asserted.

## 8. Transfer, negative knowledge and reproducibility

No fresh finite contraction is needed. For the literal spin and vacuum identities use the pinned exact receipt in the dictionary, and for the large-h inputs use the previous receipts. This paper argument can be reproduced by the displayed coordinates, estimates and scale choices, without the FIXED52-generated arrays. The numerical exponent 3/4 was chosen for convenience: any a with 2/3<a<1 would make delta=h^a work. There is no numerical h-threshold in this proof.

The three practical clusters for native implementation are:

1. Massive core square/coercivity and closed graph on common invariant domain, parity and group-action binding; reuse source massless-charge identities and CELL1.
2. Two-well finite normal identities (previous exact certificate), normal form invariance, polar-coordinate metric/Jacobian comparison and IMS localization, with the abstract rank-two lemma (*) and index transport developed separately on a generic graded Hilbert space.
3. Large-h odd-gap and three-vector Gram endgame, using the explicit scalar-block fast lift and uniform tail argument rather than importing a general internal-block inverse.

The exclusions matter: setting h=0 before counting the moving well misses one line; merely exhibiting two approximate ground vectors does not bound the dimension; discarding gauge-tangent derivatives without metric comparison is not valid; claiming triviality of a character of a torus alone is not valid (use the full connected semisimple stabilizer); and fixed-coupling compactness is not uniform in h. No new governance or dispatch is proposed. No source or workflow was changed on the Assistant's branch.
