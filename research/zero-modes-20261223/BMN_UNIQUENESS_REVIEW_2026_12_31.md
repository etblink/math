# SU(2) uniqueness reviewed from the physical graph to the dimension bound

31 December 2026 Pacific. Review of [2f01bd72](https://github.com/etblink/math/tree/2f01bd722aaf7ab742f0b44045b947e9a29118bb). Analytical (A) and finite exact checks (C). This is a self-review by the author of the preceding research notes. No Lean execution or qualification. No priority claim.

## Decision

I found no counterexample to the conditional upper bound. The original chain still relies on analytical identifications, and its separated-chart limits need more detail before translation to Lean. I would shorten the proof. Two additional charge polarizations give a direct lower bound on the odd space at **every** positive coupling. The only large-coupling states required for the upper bound are explicit test vectors. One chart and its rotated overlaps suffice. This review spells out both arguments so another reader can try to break them.

| Part of the argument | Assessment | Needed for the shorter upper bound |
|---|---|---|
| Physical massless kernel, rotation invariance | Same operator in the local existence and ZMI1 statements | Yes |
| Massive charge square, symmetry, graph | Consistent with the source after a generator sign conversion | Yes |
| Small-h localization | The quadratic lower comparison gives rank at most two | Yes, only this direction |
| Recovery of the two normal ground vectors | Sound conditional on the stated stabilizer and action identifications | Needed for the exact index value only |
| Odd concentration, fixed annuli, large-radius tightness | No fatal estimate found. Additional limit details below | Bypassed by the weight bound |
| Fast vacuum, correction, Weyl lift | Needed for a separated trial | Yes |
| Full multichart profile theorem | Additional compatibility arguments required | Bypassed by one projected test |
| Final count | Use the spectral inequality on a three-dimensional span | Yes |

The independent lower bound is [FIXED52 local existence](FIXED52_LOCAL_EXISTENCE_2026_12_31.md), still L in this review. The upper-bound argument uses no FIXED52 hypothesis. No conclusion here concerns a gap of the massless physical Hamiltonian.

## 1. Scope, primary source and conventions

I recovered the [preprint PDF](../../preprints/The-unique-threshold-bound-state-of-the-SU-N-BFSS-model-September-24-2026/paper.pdf) from this repository at the review commit, Git blob c19590484e2264521ab8cc87223dbf2386afcf26. I checked the charge, angular and gauge conventions in §2, the small-coupling comparison in §3, the slice and overlap formulas in §§4–5, and the gap and recovery arguments in §7. Compare especially (2.1)–(2.8), Lemma 4.3, Lemma 5.3 and Lemmas 7.3–7.5. This is a targeted comparison. I did not verify the general-rank induction or every estimate in §6. The preprint's route to Lemma 7.3 uses concentration. The alternative below only uses the square on smooth invariant inputs and a circle decomposition. No claim of novelty is intended.

The model in [Fixed52End.lean](../zero-modes-claude-angular-20261230/lean/Fixed52End.lean) is the same normalized physical adjoint square as in [ZeroModeInvariance.lean](lean/ZeroModeInvariance.lean). In the BE source, the definition is (1/16) times the adjoint square of the closed column on the physical space with unchanged operator domain. The equation H0 f=0 gives zero closed column by the weak form tested on f. ZMI1's zero_mode_graph and zero_mode_rotation_invariant supply the graph implication and the Haar fixed-point statement. [CSQ-F2](../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSCSQF2OriginalCommonSquare.lean) supplies the squares for **basis** charges. [CELL1](../colour-cell-20261223/lean/ClosedMultiplet.lean), closed_mixed_pairing, removes the mixed real coefficients when passing to a real unit spinor. A basis-square identity alone would leave the cross terms undetermined. The remaining massive identity used here is a form identity on smooth gauge-equivariant fields. In Core.lean the row of gammaTwo contributes -gamma_i gamma_j v after transpose for i<j. Expanding the kinetic-mass cross term produces m p·R x and -im theta^t skew(sum A_i L_i^t) theta. The latter is the common fermion mass plus the spin part of mJ(R), by the polarized matrix identity in the dictionary. The bracket-mass cubic is common to the three spinors and the quadratic mass term is common by CAR. Thus the comparison of the three forms can be made directly on this core without declaring a common self-adjoint domain for massive squares. The averaged differential expression used for the small-h bound also requires the massless kinetic, quartic and Yukawa formula. Its sign and factors agree with the preprint (2.4) and the vacuum differentiation below. This form identity away from the wells is a separate source-binding obligation. The massless dilation transports the identity to h>0. The lemma invariantCore_equivariant in GaugeCore.lean has f(gx)=U_c(g) f(x). This is needed both for polar coordinates and for the missing momenta on a separated slice.

**Sign conversion.** Use zero-based indices. Let E_ij have upper entry +1 and lower entry −1. In the [operator dictionary](BMN_LITERAL_OPERATOR_AND_VACUA_2026_12_31.md) and the paper,

    J_ij = p·E_ij x + (i/4) sum theta^t gamma_i gamma_j theta
         = x_j p_i - x_i p_j + spin term.

In [RotationAlgebra.lean](lean/RotationAlgebra.lean), def J and [CoreRotation.lean](lean/CoreRotation.lean), rotation, the orbital and spin terms both have the opposite signs. Thus J_ij here is **minus** the repository's CoreRotation.rotation i j. The derivative in ZeroModeInvariance.generator_eq is +i times that Lean generator, i.e. -i J_ij here. Reversing both signs merely swaps the roles of the two comparison polarizations below. Reversing only one breaks the common rotation law. The J on the right of every formula below uses the paper convention.

The native paired 7–8 plane is already a star plane. Proper conjugation by star-plane rotations produces each needed coordinate plane with its spin lift. Infinitesimally the skew Clifford lift is a Lie representation by CAR. Its exponential implements the prescribed orthogonal action. The product identity for conjugation follows by conjugating the Lie algebra coefficient and exponentiating, with no free scalar phase. The full turn in this plane acts by native fermion parity Pi as in [the central-turn calculation](ZERO_MODE_PARITY_AND_INDEX_2026_12_31.md). Identification with the actual paired unitaries, including commutation with the gauge action, is an explicit binding to check in Lean. One analytical check on possible scalar phases is that the spin and color bivector matrices commute, acting on different label factors. The Clifford lift of the color rotations agrees with the prescribed CAR implementation up to a character by irreducibility. The connected SU(2) cover has no nontrivial continuous character and its center acts by the product of 16 minus signs.

## 2. Direct odd gap from two auxiliary spinors (A+C)

Put D=D_u(h,m), m>0. Let q be the gauge-invariant averaged massive charge form and use the connected fixing torus G of the dictionary. Work initially on the gauge- and G-invariant smooth compact core. The signed coefficient R_ij(v)=s_j v^t gamma_i gamma_j T v has only the following upper-triangular entries for these three real unit spinors. Here u is the explicit rational spinor from the dictionary.

| spinor | 01 | 34 | 56 | 78 | sum |
|---|---:|---:|---:|---:|---:|
| u | 2 | −1 | −1 | −1 | −1 |
| a = gamma_0 gamma_2 u | −2 | −1 | −1 | −1 | −5 |
| b = gamma_0 gamma_3 u | 2 | −1 | 1 | 1 | 3 |

All entries, including zeros off these four planes, are checked in [the script](check_bmn_uniqueness_audit.py). The mixed-block gamma product defining b is just a way to specify a test spinor. No mixed-block spatial symmetry of the massive operator is being used.

On the fixed core the four commuting generators agree on inputs. Indeed each difference is a generator of G. Write J=J_78 and j(f)=<f,Jf>. From the charge square on gauge-invariant inputs,

    ||D f||²   = q(f) -   m j(f),
    ||D_a f||² = q(f) - 5 m j(f),
    ||D_b f||² = q(f) + 3 m j(f).

The last two norms are taken in the ambient physical space. The auxiliary charges can take vectors out of the G-fixed space. Only D needs to preserve it. Positivity gives

    ||D f||² >= 4m |j(f)|,
    ||D f||² >= (4/5) q(f).

The second assertion follows by writing the selected square form as four fifths of q plus one fifth of the a form. It improves the previously sufficient factor 2/3 for this literal choice. The first assertion by itself gives **no odd gap** for a mixed-weight vector. An equally weighted superposition of +1/2 and −1/2 has j(f)=0.

Use the circle generated by J, of period 4 pi. It preserves the gauge- and G-fixed core, since all four rotations commute. Its action at 2 pi equals Pi. The massive average q is invariant under this circle by spin covariance and orthogonality of the spin basis. The same holds for the selected **squared norm** by q-m j. No commutation of D itself with J is needed. For a Fourier component f_k of weight k in (1/2)Z one therefore has

    ||D f_k||² >= 4m |k| ||f_k||².

A direct justification for summing uses the Hilbert-valued function t -> D exp(-itJ)f. For a smooth core input the orbit is smooth on common compact support and the first-order operator passes through the circle integrals. Its Fourier coefficients are D f_k. Parseval and invariance of the squared norm give sum_k ||D f_k||²=||D f||². Ordinary Parseval gives the corresponding norm sum. For odd f, integer k components vanish by the 2 pi sign. Hence

    ||D f||² >= 2m ||f||²       (odd, gauge and G fixed).             (1)

Project core approximants to odd parity before taking the selected graph limit. Pi preserves the core and anticommutes with D, so convergence holds in graph norm. The final inequality has no J on either side. In particular this step needs no simultaneous domain assertion about an unbounded rotation generator and a general closed-graph vector. With the Lean sign convention the two signed differences on one k are interchanged and the absolute bound is unchanged.

**Relative to prior proofs.** This is independent of h, of the existence of a massless vector and of any slice compactness. It uses the massive square, the full-turn sign and the fixing torus. It vanishes with m. It makes no statement about the unrestricted massive single-charge square or about a positive massless threshold.

## 3. From (1) to a bound on the number of massive zero modes

Take m=1. The constant-symbol cutoff and mollification proof in [the dictionary, §6](BMN_LITERAL_OPERATOR_AND_VACUA_2026_12_31.md) uses the maximal distributional realization of a symmetric operator with smooth locally bounded potential. The derivative commutes with convolution and the polynomial commutator is controlled on each fixed compact support. Gauge and G averaging commute with D, since u is G-fixed, so the restricted smooth core is graph dense. For h in a compact positive interval the scalar lower bound, affine fermion bound, and the coercivity in §2 control the common weighted Sobolev norm (gradient, radius, brackets). The reverse estimate follows by the triangle inequality for the charge. Compact graph embedding follows by the radius tail and local compactness, also consistent with the CELL1 compactness donor. On this common domain, (D_h-D_k) is (h-k) times a fixed bracket multiplier bounded in graph norm. The resolvent identity gives local norm-resolvent continuity. This comparison uses no uniformity as h approaches 0 or infinity.

Self-adjointness, compact resolvent and oddness imply that a positive eigenvalue lambda of D² has equally many even and odd eigenvectors, by D/sqrt(lambda). Thus (1) implies

    spec(D²) subset {0} union [2,infinity),
    2 ||(1-P_h) f||² <= ||D_h f||²,   P_h=projection onto ker D_h.   (2)

The gap is for the selected massive charge squared on the specified invariant space. P_h is also the projection of D_h onto (-1,1), with endpoints in its resolvent set. Its rank is locally constant by norm continuity of this spectral projection and hence constant on the entire connected interval h>0. In particular a small-h upper bound on rank suffices. There is no need to continue an index through h=0, compute its value at h=0, or exclude additional paired massive zero modes by a separate large-h argument.

**Small-h check.** For the [two-well estimate](BMN_TWO_WELL_INDEX_2026_12_31.md) I checked the following points.

1. Dilation y=h x gives the factors h²/2 on the kinetic energy and h^(-2) on U, with W affine in y. The nonzero well is one orbit of radius sqrt(6). The right polar frame X=O(sqrt(2)I+S) has no residual continuous color multiplicity. A field on that orbit is determined by gauge covariance. The full inverse metric is compared with its block diagonal value at S=Z'=0 **before** discarding orbit derivatives. The Jacobian conjugation costs O(h²/delta), including its first derivative.
2. The script independently differentiates the scalar squares at the two wells. The 27-dimensional Hessian spectra are {4:9,1:18} and {0:3,4:1,9:18,16:5} with multiplicities after the colon. The three zeros are precisely the skew gauge directions. It reconstructs the skew fermion matrix B by differentiating the charge multiplier with the original row ordering, before averaging over the sixteen basis charges. With the convention (i/2) theta^t B theta the resulting -4B² eigenvalues are 9 (48), and 25 (16), 49 (32), respectively. The two Pfaffians of 2B in native order are 3^24 and 5^8 7^16, positive. The bosonic floors 18,38 cancel the fermion minima. Each unconstrained normal model has a single even zero line and gap at least one. Restricting to admissible vectors cannot add normal ground lines.
3. The two independent small scales are correctly ordered. For delta=h^(3/4) the cubic remainder is O(h^(1/4)), the IMS cost O(h^(1/2)), and the exterior energy grows at least as c h^(-1/2)-C. The rank-two lower bound (*) follows by extending cut-off normal fields by zero, using the oscillator gap and the squared partition. The two coefficient functionals are continuous in the physical norm. Applied on ker D_h, where q=0 by §2, (*) makes their joint map injective. This proves rank at most two for small positive h, hence for every h>0 by (2).
4. For the separate exact index claim, Gaussian cutoff recovery requires that both normal lines descend with the specified group action. The connected semisimple stabilizer argument is valid on the indicated covers once their lifted actions agree. A torus alone would allow nontrivial characters. This recovery is dispensable for the upper bound. The old caution about additional paired zero modes at intermediate h was appropriate for an index argument alone. Inequality (1), if bound as stated, rules them out.

## 4. A single projected separated trial below the gap

The old argument targets charge norm tending to zero. Equation (2) requires only a Rayleigh quotient strictly below 2 on a three-dimensional subspace. Here is a fixed-cutoff alternative that uses one chart and leading overlaps with its torus rotations. Keep m=1. All limits at fixed smooth cutoffs are h -> infinity.

**Local input.** Use [the separated calculation](BMN_SEPARATED_LEVEL_TWO_2026_12_31.md), §§1–3, with e=8. The slow coordinate b lies in b_8>0 and the physical column is x_8=b_8 q_c for a unit color vector q_c. The remaining fast variable is transverse in color and scaled by sqrt(h). For a smooth compactly supported slow test f in the open hemisphere, write I_h f for the corrected lift, extended by gauge covariance. It is enough that

    ||I_h f|| -> ||f||,      ||D_u I_h f|| -> ||D_u^s f||,

where D_u in this display acts on the ambient gauge space before G projection. These limits follow from the explicit order h^(-1/2) correction. Choose a physical fast cutoff equal to one near the commuting set and zero outside a fixed tube. Gaussian tails make this harmless for each fixed support. Equivariance under the remaining SO(2) holds for the neutral fast line and for the correction, because E, the slice equation and its coefficients intertwine that action. The full sections are smooth there and the cutoffs allow smooth extension by zero.

I checked the delicate local cancellations. The algebraic derivative of the density square root contributes +i theta_s(A_e)/b_e. Substituting the gauge relation in the missing momentum contributes the opposite vacuum term, from the sum of two equal-color contractions of size 1/2. Since [fast,fast] is slow, there is no t p_t term. The remaining fast Gaussian derivative and the centered bracket polynomials have bosonic excitation two. The oriented exterior-volume derivative and the zero-mean even quadratic spin action have fermion excitation two. The residual A thus has E² A=2 omega A, and subtracting h^(-1/2) E A/(2 omega) cancels it. Omitting the correction would leave an order-one error. The previous receipt's nonzero radial residual alone invalidates that simplification. All estimates here are on fixed compact slow support away from the chart boundary.

**Choice of test.** Let Omega be the normalized full-space slow Gaussian times its even T vacuum. Each slow charge kills it, since the averaged nonnegative form vanishes. On b_8>0 take f=b_8 Omega, initially as a limiting form test. It can be cut off smoothly to b_8>=epsilon and |b|<=2M with a ramp ending at 2 epsilon and an outer ramp starting at M. In the inner layer the factor b_8 cancels the O(1/epsilon) derivative, giving O(epsilon) squared error. The Gaussian controls the outer errors. Thus both the norm and the slow charge output converge to those of the limiting hemisphere test as epsilon decreases and M increases. In full-space Gaussian normalization the eighth-coordinate variance is 1/2. The limiting hemisphere integrals are

    ||f||² = 1/4,      ||D_u^s f||² = 1/4.

Indeed the derivative of b_8 has unit length, the Clifford multiplier squares to 1/2 and the half-space has Gaussian mass 1/2. The uncut test need never be lifted at finite h.

**Sign and overlap.** The slow even ground and the fast oriented line transform under b -> -b with the combined positive sign. At the anchor gamma_8, the negative eigenspace is the high eight modes. A spatial half-turn gamma_7 gamma_8 maps the high wedge to the low one with determinant +1. The color half-turn about fast color 0 has lift given by the ordered product of the sixteen color-(1,2) bivectors. Moving all slow factors to the right takes 120 swaps. In fast color-complex polarization the product of the sixteen color-1 Majoranas carries the high mask to the low mask with phase +1. The slow volume acts by +1 on the T vacuum. The sign extends over the connected sphere by spatial covariance. The earlier script checks the ordering, mask, phase and grading. The real spin rotation on the fast exterior space acts by the ordinary exterior action, with zero infinitesimal scalar term since the spin matrix is traceless. The slow ground line is fixed by the connected block spin groups. Its scalar Gaussian is unchanged under these block rotations.

Consequently the slow function corresponding to the chart test on the double cover is F(b)=|b_8| Omega(b), with half the full-space measure for norms and overlaps. Use the same even extension of the scalar cutoffs. A signed b_8 in place of |b_8| would average to zero. This sign check is essential.

For clarity, the only compatibility statement required is, for each fixed g in G and fixed smooth cutoff test,

    lim <I_h f, U_g I_h f> = (1/2) integral_R9 <F(b), (U_g^s F)(b)> db.

Here F includes the cutoffs, and U_g^s is the slow action. To verify it, remove both O(h^(-1/2)) corrections by Cauchy–Schwarz. Work in the original slice on bounded |t| and put e'=g e. The new separating color vector is (b dot e')q_c + t_(e')/sqrt(h), with t_(e') the contraction along e'. If its length tends to zero the rotated test vanishes by its fixed inner cutoff. On the remaining overlap |b dot e'| is bounded below, with a fixed sign on each component. Align the new color axis by a small rotation after the possible Weyl flip. With a common sign chosen on the double cover, b'=b+O(1/h) and

    t'_i = t_i - b_i t_(e')/(b dot e') + O(h^(-1/2))

in a common spatial frame, uniformly on bounded t. Hence the orthogonal projection of t' onto b-perpendicular tends to that of t. The normalized chart Gaussian has factor |b dot e|/|b| times the perpendicular Gaussian. Division by the square root of physical chart density, proportional to |b dot e| h^(-4), gives the same ambient factor h^4/|b| in either chart. In the original flat pullback the h^4 cancels. The small frame rotation tends to the identity in finite-dimensional spin space and the possible flip has the sign just computed. Pointwise convergence and bounded convergence on compact b and bounded t follow. For the tail of the overlap use Cauchy–Schwarz with the first test's Gaussian tail and the uniform whole norm of the rotated test. This avoids any assumption about a uniform coordinate transition on an unbounded t set. Integrating the hemisphere gives the half-cover formula. The same argument works when a cutoff vanishes at a boundary by smooth extension by zero.

**Projection.** Let P_G be normalized Haar averaging. The 7–8 angle has uniform marginal on the circle, since the sum-zero torus projects onto this angle. All other factors of the slow vacuum are invariant. For the limiting test,

    P_G^s F = (2/pi) sqrt(b_7²+b_8²) Omega,
    lim_cutoffs lim_h ||P_G I_h f||² = (1/2)(4/pi²)(1/2+1/2) = 2/pi².

For each fixed cutoff, the overlap formula and |<w,U_g w>|<=||w||² permit Haar dominated convergence. Then use L² continuity of the slow orthogonal projection to remove the slow cutoffs in this scalar limit. The fraction of norm squared retained tends to 8/pi². The selected charge commutes with G and its output norm cannot increase under projection. Therefore

    limsup_cutoffs limsup_h ||D_h P_G I_h f||² / ||P_G I_h f||²
       <= (1/4)/(2/pi²) = pi²/8 < 5/4 < 2.                          (3)

Here the outer limit can be along epsilon=1/n, M=n. The bound concerns the squared-charge Rayleigh quotient, not its square root. Choose ONE sufficiently good smooth cutoff, then take h large, for a quotient below 3/2. There is no need to claim a uniform lift estimate in n. The projected trial remains supported in |x|>=epsilon because the primary slice has |x_8|>=epsilon and all operations in the projection preserve radius.

## 5. Closing the upper bound

Suppose two orthonormal physical massless zero modes phi_1, phi_2 exist. ZMI1 gives invariance under the paired rotations. The full-turn identity makes them even and the embedded torus fixes them. For d=27 let S_h phi(x)=h^(d/6) phi(h^(1/3)x). Then D_u(h,0)S_h=h^(1/3)S_h D_u(1,0) on the core and in distributions on these inputs. Choose a fixed smooth radial cutoff chi equal to one near zero and supported in |x|<epsilon/2, using the fixed epsilon from (3). Put z_i=chi S_h phi_i. Their Gram matrix tends to the identity by L² concentration under dilation. The massive charge outputs are the cutoff commutators and the linear mass multiplier applied to z_i. The first terms vanish in norm since their support is separated from zero. For the second, split at radius eta and use the O(eta) multiplier bound inside and boundedness on the remaining fixed support, then let eta decrease. This uses no moment of phi_i. The maximal-to-minimal graph proof in §2 of the paper, or the localized core approximation, puts z_i in the restricted massive graph. The distributional charge has support in the same closed ball.

For sufficiently large h the z_i span two dimensions with uniformly vanishing Rayleigh quotient there (the smallest Gram eigenvalue tends to one). Their supports and their charge supports are disjoint from those of the single projected trial. Thus the direct sum is a three-dimensional graph subspace with every nonzero quotient strictly below 2. A kernel of rank at most two leaves a nonzero vector of this subspace perpendicular to it. This contradicts (2).

This gives the conditional analytical upper bound dim ker H0<=1. It avoids assuming a finite-dimensional massless kernel, a discrete massless spectrum, or the existence of two normal recovery vectors. If the local FIXED52 theorem and these identifications are accepted on the same operator it gives the matching lower bound. The full composition has no Lean or CI evidence here.

## 6. Audit of the longer route retained for comparison

- [Odd nonconcentration](BMN_ODD_CONCENTRATION_2026_12_31.md). The logarithmic cutoff bound and h^(1/3) dilation scale correctly. The single plane need not preserve the full massive model at this stage. Apply its massless estimate on projected smooth odd approximants after localization, then pass the final scalar inequality. The expression Jg for a general closed-graph g should be read through this approximation, since global membership of g in Dom J was never shown.
- [Fixed-annulus profile](BMN_SEPARATED_LEVEL_TWO_2026_12_31.md), §5. On compact chart supports the fast cutoff has commutator O(1/L) after division by sqrt(h). The slow and fast odd symbols anticommute. Differentiating the b-dependence leaves only p_t and t terms, controlled by the raw first moments. Testing against the normalized Gaussian bounds the projected slow derivative without a t² norm of the state. The profile equation needs localizers equal to one on the test support, with fast tails truncated or estimated. A complete direct proof of this route should explicitly exhaust the punctured quotient by compact annuli, identify local subsequential limits by testing against the overlapping lifts, control the full quotient norm by a squared partition, and transport G invariance. A global L² profile does not follow just by naming local limits. Collision removal by a cutoff costs O(epsilon^(7/2)) in derivative norm for a bounded test in nine dimensions. The shorter proof does not depend on the general profile step.
- [Uniform tightness](BMN_UNIFORM_TIGHTNESS_2026_12_31.md). With lambda=hR³, mu=R² the large-mass regime makes the affine matrix negligible relative to mu². When mu/sqrt(lambda) is bounded the mixed fast-slow mass anticommutator vanishes, even when the ratio does not tend to zero. Projecting the uncut equation is justified by Gaussian moments on the bra, and the common neutral vacuum is needed for all sixteen equations. The dyadic IMS loss and factor 16 in the tail estimate agree with the support ratio four. Fixed-h compactness alone would not imply this estimate.
- [Original three-vector comparison](BMN_ODD_CONCENTRATION_2026_12_31.md). Its Gram proof is correct when all three residuals vanish. The new trial in (3) has only a strict subthreshold quotient. Substituting it in the old vanishing-residual proof without changing the argument would be invalid. The disjoint-support construction in §5 is the replacement.

## 7. Checks and remaining review risk

From the repository root run the following with Python 3.12 and the standard library. The new script checks the pinned sources against Git blob IDs, constructs gamma matrices by Kronecker products, compares them with the literal signed permutations and uses a separate implementation of the vacuum calculations. It does not parse full Lean semantics.

    d=research/zero-modes-20261223
    python "$d/check_bmn_spin.py" . --output /tmp/bmn-spin.json
    cmp /tmp/bmn-spin.json "$d/bmn_spin_receipt.json"
    python "$d/check_bmn_separated.py" . --output /tmp/bmn-separated.json
    cmp /tmp/bmn-separated.json "$d/bmn_separated_receipt.json"
    python "$d/check_bmn_uniqueness_audit.py" . > /tmp/bmn-review.json
    cmp /tmp/bmn-review.json "$d/bmn_uniqueness_audit_receipt.json"

All three comparisons passed in a workspace containing the relevant GitHub files. The new script also gives identical output under python -O. I used the repository connector and the pinned PDF. I checked the relevant entries in the stored V7 catalogue and the source statements directly. I did not rebuild the repository-wide historical network, run Lean, replay the FIXED52 proof tree or dispatch CI.

The new script constructs the two scalar Hessians as Gram matrices of linearized potential squares. For the fermion check, let M be the sum over all charge labels and all coordinates of the kinetic coefficient column times the transpose of the derivative of the potential coefficient column. Differentiation by p=-i grad supplies -i, averaging divides by 16 and passing to the skew part gives 2B=(M^t-M)/8. This cross-check starts from the row-ordered multiplier rather than assuming the proposed C48 factorization. The symmetric-matrix polynomial and moment tests determine multiplicities. Skew elimination computes the Pfaffian separately. Reversing the bracket sign in the fermion derivative while keeping the chosen well and scalar Hessian fixed gives the same trace of -4B² (1968), but changes the fourth trace from 86832 to 234288. A second-moment check would miss this error. The script also checks the two opposite shifts and their sensitivity to a missing plane or a flipped coefficient. The earlier scripts remain essential for the all-spinor mass algebra and full Weyl signs.

**Questions for an independent reader before formalization**

1. Starting from the literal mass perturbation and rotation action, verify the sign conversion, the three square forms and circle Parseval on invariant core vectors. In particular try to invalidate the 2m bound without assuming the auxiliary charges preserve G.
2. Test the single-chart step independently. A phase on the reflected overlap, an incorrect density factor, or evaluating D on a cut-off before controlling its derivative would affect (3). Check the fixed-cutoff order and the invariance of the chosen slow vacuum.
3. Check the form-domain maps and the polar metric comparison for the rank upper bound. Confirm the one-sided implication from the BE kernel suffices, with no identification of arbitrary massive and massless graph domains.

No formalization is included. These focused checks are more valuable now than extending the already longer compactness route. The old notes stand as separate arguments with their original evidence levels.
