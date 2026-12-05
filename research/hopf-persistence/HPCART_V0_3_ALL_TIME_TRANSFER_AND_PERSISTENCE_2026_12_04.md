# HPC-ART v0.3 — Adversarial Claim C audit and all-time asymptotic transfer

Date: 2026-12-04 Pacific. Baseline 53135e6dfe5c4602136b148b6f343d4f01297480. Disposition: INTERNAL_SOURCE_BOUND_ANALYTICAL_DERIVATION, all-time refinement of the restricted asymptotic channel theorem. No external referee, novelty certification, new Lean qualification, arbitrary physical initial-state theorem, asymptotic completeness, or zero-mode conclusion. Main unchanged. All prior positive and negative records retained. Arithmetic track remains stopped at AH5-B.

## 1. Source and adversarial review

Reopened the exact previous Claim C memorandum, blob a821941bc9189163c05e218913ab502a554adfe6 (baseline commit above); ART-CHANNEL blob 88c793f99e560ded61d2d1667ae5262248037d9f; ART-WEYL blob 4e0827f93ee44fc1b9b45e2427dc89bd48cdfb16; ART-SOURCE blob 31c4d3258a413396c4f12f6bc3dca69bfa3e919d; ART v0.2 blob 62771e8b85d08a1d83ccd3ce17b6de05ffb52be2; original Gamma9 b9b8192055c70f0d001d7982669b9823c55562ed. All source-bound domain, gauge phase, projected cancellation, level-selection and occupation readout premises inherited, not requalified here. In particular formal L0C1 RED remains and CSQF2 natural square remains the qualified input. The following independent *analytical* review is not a full independent re-execution of historical evidence.

The v0.2 source differential action H=-Delta_X/2+u+Yuk on the literal invariant compact smooth core follows by core preservation under the original charges and the qualified equality of their natural squares to H (ART-SOURCE). No need to suppose all of D(H) is a smooth core. The tube gluing uses the actual exterior SO3 implementation, real determinant section, explicit Weyl phase and compact slow support. There is no global trivialization of the rank-eight Hopf bundle in this argument. The compact chart control is valid: choose finitely many smaller compact subcharts covering the two spheres, local smooth color rotations, local normal frames, and the global smooth determinant. On these subcharts the coefficient maps and all needed finite derivatives are bounded. No derivatives of a partition of unity enter the intrinsic differential operator. The actual coordinate volume factor after removal of s^3 is s^8 ds times det(I-e²zz^T), with the color normalization and orientation double-cover factor as in v0.2. On cutoff support this determinant is at most one. The radial and transverse coefficient errors are O(s^-1 e² |z|²)L and O(s^-2 e² |z|³) partial_z; angular error O(s^-2 e |z|) on horizontal derivatives of order <=2 including differentiated coefficient. These have the stated dimensionless factors and no additional Jacobian potential.

The previous Sobolev estimate is valid by its weighted Hardy-Pitt proof: the highest derivative after removal of the pure second slow derivative by Q0 is three, not four; all relaxed Hardy powers are <9/2, and the cutoff at s=R^-1 costs exactly eta=R^-3/2 in both endpoint norm and commutator. The outer cutoff limit is taken at fixed finite time, not uniformly in arbitrary time. The free factorization gives m_g>0 on the entire time axis for each fixed nonzero normalized L2 state (not uniform in g); the earlier gap threshold 450 epsilon/m_g is consistent. No numerical value of the construction-dependent constant C or optimality claim.

New audit finding: the relaxed estimate treats the third slow derivative as eta s^-1/2, which is insufficient for a direct integrable-in-time bound. It is not necessary to relax that term. Keeping its original order gives the stronger theorem below, rather than claiming the previous proof alone gives all-time control.

## 2. Notation and consolidated statements

H is exactly originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData on the literal SU2 physical equalizer in L²(R27,C^(2^24)). H_R=R²H. K={g in L²(R9,C256):g(-x)=P_s g(x)}, h=-Delta_R9/2. J_R is the undressed contraction of v0.2, K_R=J_R^(2) the corrected lift on smooth compact punctured parity core. U_R(tau)=exp(-i tau H_R), U(tau)=exp(-i tau h), g_tau=U(tau)g; physical time t=R² tau. Let eta=R^-3/2 for R>=1.

C-finite (previous Claim C, affirmed): for g in H^(7/2) intersect K,
 ||U_R(tau)J_Rg-J_Rg_tau|| <= C eta (||g||_{dot H^(3/2)}+|tau| ||g||_{dot H^(7/2)}).
This requires no decay or moment hypothesis.

C-global (new): for g in H^(7/2) intersect W^(3,1)(R9,C256) intersect K, define
 N(g)=||g||_{H^(7/2)}+sum_{j=0}^3 ||nabla^j g||_1.
Then
 sup_{tau in R} ||U_R(tau)J_Rg-J_Rg_tau|| <= C eta N(g).
Here C is independent of g,R,tau. W^(3,1) is the inhomogeneous space of integrable weak derivatives through order three, and norms on derivative tensors use fixed Euclidean conventions. No optimality assertion.

A-global (new qualitative extension): for every fixed g in K,
 lim_{R->infinity} sup_{tau in R} ||U_R(tau)J_Rg-J_Rg_tau||=0.
The proof is density using the uniformly bounded contractions, not a uniform rate on the unit ball of K. C-global also yields uniform asymptotic isometry of J_R on the whole orbit; A-global extends that conclusion to every fixed g.

B-global (new qualitative extension): for every fixed normalized g in K, all v0.2 readouts converge uniformly for ALL real scaled times to their slow expectations, the reconstructed gamma field converges uniformly on S8 x R, and for each sufficiently large R (depending on g) its positive eigenbundle has rank eight and is isomorphic to the original Hopf bundle throughout ALL real times. The analogous uniform error is O_g(eta) for g in C-global's regularity class. This is an all-time statement at sufficiently large R about the specifically prepared initial state J_Rg/||J_Rg|| and the reconstructed observable family, not an invariant of arbitrary states, an exact finite-R Clifford algebra, state topological charge, or a soliton stability result. No extrapolation to unrelated scales.

## 3. Sharpened graph and lift envelopes

Write s=|x|, e=eta s^-3/2, cutoff support s>=a=R^-1 so e<=1. In the notation of Claim C section 3 the uncut profile after factoring the common scalar amplitude is U0+e U1+e² U2, with U0,U1 linear in v, and U2 linear in v and s nabla v. All fast maps and their relevant derivatives have fixed polynomial-Gaussian envelopes. The second slow derivatives of v in L0F0 are exactly in the ground component and disappear in Q0. Thus order three can occur only by applying two slow derivatives to e² U2. The following ledger keeps that factor:
- Remaining leading terms s^-2 e V1 U2 contain at most first slow derivative.
- L0 and V4 on e U1 contain at most two, each bounded by s^-2 e times a polynomial-Gaussian envelope and sum_{j<=2}s^j|nabla^j v|.
- L0 and V4 on e² U2 contain at most three. For j<=2 use e²<=e; retain s^-2 e² s³=eta² s^-2 on j=3.
- Radial and transverse coefficient errors contain at most one differentiation; angular error has at most two. A third derivative in the latter therefore contains e³, bounded by e² on support. All lower derivatives obey the same s^-2 e ledger.
- Cutoff multiplication commutator [H_R,ζ] is at most first order on the uncut profile, hence at most second slow derivative of v. All cutoff derivatives supported |z|>=1/(4e), ||ez||<=1/2; coefficients after extracting s³ bounded by s^-2 e^-2 times polynomial in z. Uniform Gaussian-tail L2_z bound O(e^3) suffices to absorb e^-2 into e, even at e=1. No third derivative comes from this commutator.
- Direct lift difference e U1+e² U2 gives eta s^-3/2 v and eta² s^-2 nabla v; the e² v term is absorbed by the first. No derivative of v beyond one.

Combining the exact cancellations and integrating the envelopes in the actual norm gives
 (G*) ||H_R K_R v-J_R h v|| <= C [eta sum_{j=0}^2 ||s^(-7/2+j) nabla^j v||_2 + eta² ||s^-2 nabla³ v||_2],
 (L*) ||K_R v-J_R v|| <= C [eta ||s^-3/2 v||_2+eta² ||s^-2 nabla v||_2].
All constants uniform in annulus and R as long as s>=a. We do not invoke the invalid global Hardy exponent 5 on v; low-order terms with the more singular weights are absorbed using e<=1 on support. Relaxing the retained third derivative recovers (G) of the previous Claim C exactly, since eta² s^-2 <= eta s^-1/2 there. The sharper estimate uses no fourth derivative or new fast-state cancellation. It follows from the existing fixed differential expression and derivative ledger.

## 4. Integrable residual on the entire free orbit

First use parity-compatible Schwartz g, and smooth inner and outer cutoffs kappa as in Claim C, a=R^-1 and b>2a. Let w_{R,b}(tau)=K_R kappa g_tau. It is norm differentiable and in D(H_R), with continuous H_R w_{R,b}, on every finite interval by the inherited compact-core argument. Its residual splits exactly into graph defect, J_R[h,kappa]g_tau and (J_R-K_R)kappa h g_tau. Define
 F(tau)=sum_{j=0}^2 ||s^(-7/2+j) nabla^j g_tau||_2,
 G(tau)=||s^-2 nabla³ g_tau||_2.
For Schwartz these norms are finite, including at the origin (all powers <9/2). Leibniz for kappa gives uniform constants: differentiated cutoffs are bounded by C_j s^-j. For the retained third derivative in (G*), terms with j<=2 acquire eta² s^(-5+j), absorbed into eta s^(-7/2+j) on s>=a; the uncut j=3 term retains eta² s^-2. Applying (L*) to kappa h g_tau uses eta s^-3/2 h g_tau (j=2) and eta² s^-2 nabla h g_tau (j=3), plus derivatives of kappa absorbed into the j=2 term. For the inner commutator, eta s^-5/2 nabla g_tau and eta s^-7/2 g_tau dominate its terms on a<=s<=2a, with fixed constants as in Claim C. The outer commutator remains bounded by C(b^-1||nabla g||_2+b^-2||g||_2). Thus for each finite tau,
 ||H_R w_{R,b}-i partial_tau w_{R,b}|| <= C [eta F(tau)+eta² G(tau)]+outer error.
For |tau|<=1, instead use the previous relaxed estimate to bound this by C eta ||g||_{dot H^(7/2)}+outer error. The relaxed estimate avoids requiring H^5 at small time.

For |tau|>=1 use the standard free Schrödinger dispersive inequality for h=-Delta/2,
 ||U(tau)f||_infty <= (2pi |tau|)^(-9/2)||f||_1.
It holds for vector-valued f by the explicit kernel and triangle inequality (or componentwise with dimension constant). Reference: https://sites.psu.edu/nguyen/2022/08/03/dispersion-for-schrodinger-equations/ ; the Fourier kernel gives the factor 2pi rather than 4pi for our h. For 0<alpha<9/2, split the L2 weighted integral into s<=|tau| and s>|tau|. The first part is bounded by ||U(tau)f||_infty² |S8| |tau|^(9-2alpha)/(9-2alpha), and the second by |tau|^(-2alpha)||f||_2². Taking square roots,
 ||s^-alpha U(tau)f||_2 <= C_alpha |tau|^-alpha (||f||_1+||f||_2).
All derivatives commute with U(tau). The powers in F are 7/2,5/2,3/2; in G the power is 2. Each is strictly greater than one. Therefore for |tau|>=1,
 eta F(tau)+eta² G(tau) <= C eta |tau|^-3/2 N(g).
This last use of eta²<=eta is harmless since the radial weight is retained. Integrate |tau|^-3/2 from 1 to infinity (value 2). Combining small and large times yields a uniform finite bound on the integral of the residual, apart from the outer error times the length of the particular finite integration interval.

Endpoint replacement w_{R,b}(tau)->J_Rg_tau uses the previous (L) plus discarded slow mass. Inner error <=C eta||g||_{dot H^(3/2)} uniformly in tau by Hardy-Pitt. Outer mass vanishes for each fixed tau (or compact orbit interval) as b->infinity. Duhamel, including negative times, now gives C-global: first for an arbitrary FIXED finite tau let b->infinity in the resulting inequality, so the outer commutator integral vanishes. The right-hand bound no longer depends on tau; hence take supremum over all real tau only AFTER this limit. No claim of uniform-in-time outer cutoff convergence was used. This order of limits is indispensable.

Extend to g in H^(7/2) intersect W^(3,1) by density of smooth compact functions in the intersection norm, followed by bounded parity projection. For clarity: cutoff dilates are uniformly bounded multipliers on H^0 and H^4 by Leibniz and hence on H^(7/2) by interpolation; strong convergence on dense compact smooth functions gives strong convergence on H^(7/2). On W^(3,1) the same cutoff convergence follows directly from Leibniz and tails. Mollification converges in both norms. The left side for two initial vectors differs by at most 2||g-f||_2 uniformly in R and tau, by contraction and unitarity. Thus no D(H_R) assertion for arbitrary uncut Sobolev inputs is needed.

## 5. Global extension to L2 and topological persistence

For arbitrary g in K approximate by parity-compatible Schwartz f. Uniformly in tau,R,
 ||U_R(tau)J_Rg-J_Rg_tau|| <= 2||g-f||_2+C eta N(f).
First take R->infinity with fixed f, then f->g. This proves A-global on the entire time axis; it supplies no g-independent rate.

For the norm deficit, J_R*J_R=m_R I, 0<m_R<=1, 1-m_R<=C eta² s^-3. For regular f, Hardy-Pitt gives sup_tau ||(1-m_R)^(1/2) f_tau|| <=C eta ||f||_{dot H^(3/2)}. For arbitrary g approximate again, since (1-m_R)^(1/2) is a contraction. Hence sup_tau (||g||²-||J_Rg_tau||²)->0. Normalization of the original initial state is therefore harmless uniformly in time.

Use the exact bounded observable compressions of v0.2, and AH5-A for the scalar even angular algebra if desired. For each entry the normalized physical expectation differs from the slow expectation by <=2||Psi_R(tau)-J_Rg_tau||+||(1-m_R)^(1/2)g_tau||². This goes to zero uniformly in all tau; for C-global data it is O_g(eta). For bounded even angular F the same bound multiplied by ||F||_infty holds, including bounded Borel tests from AH5-B. This is an estimate on the expectation law, not a discrete arithmetic selection mechanism.

The global conditioning proof in previous Claim C section 6 applies to all fixed nonzero normalized L2 g: finite-time positivity of A by the hyperplane null-set argument, continuity in tau, and the two-sided limit A_infty obtained by the exact free propagator chirp-Fourier-dilation factorization. The latter converges in L1 density by chirp convergence in L2; the angular multiplier is scale-invariant and even. Thus m_g=inf_tau lambda_min A(tau)>0. With epsilon_R=sup of all entry errors, eventually epsilon_R<m_g/450. The original matrix inverse and Clifford error algebra gives ||A_R-A||<=9 epsilon_R, e_R<=25 epsilon_R, and
 sup_{n,tau} ||Gamma_R(n,tau)-Gamma(n)|| <=450 epsilon_R/m_g.
The inverse exists, and the straight-line homotopy has a uniform absolute spectral gap >=1-450 epsilon_R/m_g for all n,tau. Continuous in n and tau (bounded observable expectations and strongly continuous evolution); rank and positive eigenbundle identification follow at every time, and over S8 x R by the continuous homotopy. The bundle has Euler number magnitude 1. This is stronger than the finite/growing-time conclusion but still concerns the particular asymptotic channel and reconstructed operator. For fixed regular g and sufficiently large R, the uniform error is O_g(R^-3/2) for all physical t=R²tau. For bare L2 g it is o_g(1). The theorem does not establish exact charge conservation, fixed-R behavior outside this prepared family, arbitrary-state stability, actual ground-state structure or completeness of scattering.

## 6. Negative controls and stopping decision

The crux is integrability, not mere dispersion. Replacing the retained eta² s^-2 third-derivative weight by eta s^-1/2 would lead only to |tau|^-1/2 in this bound, which is not integrable. Keeping an arbitrary s^-5 weight down to the origin would exceed the permissible Hardy/weighted-integral threshold 9/2. We used neither. The estimate for large time uses free dispersion on the slow orbit, not an unproved dispersive estimate for the original interacting Hamiltonian. The cutoff limit is not taken uniformly in tau. The result remains compatible with AH5-B: absolute continuity of each angular law and absence of intrinsic rational lattice selection. Uniform-in-time convergence for each fixed g is not uniform convergence over all initial states. No new simulation or Lean/CI dispatch, because the advancement is a continuous analytic estimate; prior exact residual tests remain inherited. No new formal or external qualification. The next decision should return to the original physical existence question or preparation of the restricted theorem for independent mathematical review, rather than expanding the arithmetic track. This record consolidates A/B/C at v0.3 by reference to their source-exact proof chain; it is not yet a publication-ready monograph.
