# Uniform massive tightness at infinity for SU(2)

2026-12-31 (Pacific). Baseline 16d4dac3772fadc35331eb2676966d930d8d0188. Analytical (A), unreviewed. No Lean run, new gate, or qualification change. This is a continuation of the SU(2) uniqueness investigation, independent of the Assistant's FIXED52 source replay.

## 1. Target and exact inputs

Write d=27, r=|x|, and q_(h,m)(f)=(1/16) sum_v ||D_v(h,m)f||² over an orthonormal basis of real charge spinors. The target is:

    exists a>0, R0>=1 such that for h>=1, R>=R0,
    supp f subset {R<=r<=4R} implies
    q_(h,1)(f) >= a R² ||f||².

Here f is a gauge-invariant smooth compactly supported field. No fixing-torus invariance or parity requirement is needed for this averaged estimate. The coefficient a is nonexplicit. All norms are ordinary L² norms. This proof uses the following previous analytical identities (with native bindings still to be made):

- [Literal BMN dictionary, §§2–4](BMN_LITERAL_OPERATOR_AND_VACUA_2026_12_31.md): D(h,m) consists of a constant first-order Clifford symbol, h times a quadratic bracket multiplier and m times a linear mass multiplier. The average-square identity has scalar U_(h,m), derivative term (1/2)||grad f||² and linear Yukawa/mass matrix, bounded pointwise by C(h|x|+m). The global scalar estimate is

      U_(h,m) >= (h²/4) sum_{i<j}|[x_i,x_j]|²
                    +(m²/2)|x|²-5184 m⁴/h².

- [Separated level two, §§1–2 and 5](BMN_SEPARATED_LEVEL_TWO_2026_12_31.md): on the chart x_e=b_e q (b_e>0) with x_i=b_i q+t_i/sqrt(h), t_e=0, the flat density pullback gives

      D_v = sqrt(h) E_v(b) + D_v^s(m) + R_v^0(b) + h^(-1/2) R_v^1(b,m).

  Here q in x_e=b_e q denotes a unit color axis, not the form q_(h,m). E_v is the linear fast oscillator on neutral states with square omega N, omega=sqrt(2)|b|. Its vacuum projection P is the same for every v; its normalized section chi_b is even. D_v^s uses only slow Clifford factors, derivatives and mass. R^0 has only order-zero terms of degree at most two in t, coefficients smooth on b_e>0. R^1 is the sum of terms linear in t times slow momenta with coefficient O(1/b_e), and m times linear t. Gauge differentiation introduces no t p_t term for SU(2). In the flat measure there is no unaccounted density derivative.
- On compact separated b-support, chi_b is smooth with bounded L² norms of slow derivatives and fixed polynomial t moments. The slow averaged form has scalar mass term (m²/2) sum_i s_i² b_i², |s_i|=2 for the first three axes and 1 for the other six, nonnegative kinetic form, and slow fermion mass bounded below by -6m.

The argument below specializes the growing-mass rescaling of Proposition 7.1 and Lemma 7.2 of [The unique threshold bound state of the SU(N) BFSS model (September 24, 2026)](https://github.com/openai/math/tree/main/preprints/The-unique-threshold-bound-state-of-the-SU-N-BFSS-model-September-24-2026). It was prompted by that route, not a priority claim. This checkpoint does not certify those general-rank proofs; the new argument is given explicitly for the SU(2) scalar-block slice. The focus is ruling out escape uniformly, not merely compactness at fixed coupling.

## 2. Rescale a contradiction to a fixed annulus

If the stated annular bound fails, choose h_j>=1, R_j>=j and normalized gauge-invariant core fields f_j supported on R_j<=r<=4R_j with q_(h_j,1)(f_j)/R_j² ->0. Suppress j in the coefficients. The unitary rescaling (U_R f)(y)=R^(d/2) f(Ry) gives

    U_R D_v(h,1) U_R^(-1) = R^(-1) D_v(lambda,mu),
    lambda=h R³, mu=R².

Thus the rescaled fields g_j have norm one, support 1<=|y|<=4, and q_(lambda,mu)(g_j)/mu² ->0. In both regimes below, lambda and mu tend to infinity and mu/lambda=1/(hR) ->0. The powers are important: R² is the mass parameter of the rescaled charge, not R.

Pass to a subsequence along which either mu²/lambda -> infinity or mu²/lambda remains bounded.

**Regime I: mu²/lambda -> infinity.** By the scalar estimate and Yukawa norm bound on this annulus,

    q_(lambda,mu)(g_j)/mu²
       >= 1/2 - 5184 (mu/lambda)² - C(4 lambda+mu)/mu².

The right side tends to 1/2. Contradiction. This regime requires no oscillator argument.

**Regime II: mu<=K sqrt(lambda)** for some finite K. The scalar estimate, the bound q=o(mu²)=o(lambda) and the matrix norm bound give

    ||grad g_j|| = O(sqrt(lambda)),
    ||[y_i,y_k]g_j|| = O(lambda^(-1/2)).

Indeed 5184 mu⁴/lambda²<=5184 K⁴, and on the annulus the matrix norm is O(lambda). Both positive terms can be bounded individually.

## 3. Fixed charts and the fast leakage in Regime II

Use nine smooth real gauge-invariant multipliers on the unit annulus with sum of squares one and support where |y_e|>=c>0 in chart e. For example normalize smooth nonnegative bumps of |y_e|² which vanish up to 1/36 and are positive from 1/9 onward; at least one column has length >=1/3. A radius cutoff equal to one on the annulus gives smooth extensions with bounded derivatives. Multiplication preserves the core and gauge condition, and its charge commutator is bounded independently of lambda and mu. For each localized field, therefore, all sixteen charge norms are o(mu) (mu tends to infinity). The derivative and bracket bounds remain valid for these localized fields.

Align y_e=b_e q, and write the remaining columns as b_i q+t_i/sqrt(lambda), t_e=0. Pull back to the flat db dt density as in the previous checkpoint. The resulting psi has b_e>=c and |b|<=4. It is neutral under the remaining color stabilizer. The independent color orbit factor is fixed by gauge invariance, so its norm is the corresponding localized physical norm. The raw bounds are

    ||psi|| + ||p_b psi||/sqrt(lambda) + ||p_t psi|| + ||t psi|| <= C.

For p_b use the tangent slow derivatives and the bounded logarithmic derivative of the density b_e². For p_t use the factor 1/sqrt(lambda) in the unscaled derivative. For t use [y_e,y_i]=sqrt(2)b_e J t_i/sqrt(lambda). No derivative estimate of higher order is needed. All constants here are for a fixed chart and unit annulus, not for an expanding support.

Let rho_L(t) be a smooth radial fast cutoff, one on |t|<=L, zero for |t|>=2L, with derivative O(1/L). It preserves neutrality. Put psi_L=rho_L psi. Then ||psi-psi_L||<=C/L. For each v, using the exact slice equation,

    limsup_j ||(E_v + lambda^(-1/2) D_v^s(mu)) psi_L|| <= C/L.

Details: the full charge output divided by sqrt(lambda) is o(mu/sqrt(lambda))=o(1). The R^0 term divided by sqrt(lambda) is O_L(lambda^(-1/2)). R^1 divided by lambda is bounded by C_L(||p_b psi||+mu||psi||)/lambda=O_L(lambda^(-1/2)). The commutator of the scaled charge and rho_L is a fast first-order symbol applied to the cutoff and has norm at most C/L; the slow derivative sees no t-cutoff derivative. This step does not require mu/sqrt(lambda) to tend to zero.

Expand the square of the displayed fast-plus-slow operator. The mixed anticommutator has no term proportional to mu: the slow odd mass Clifford factors anticommute with the fast odd factors and their multiplication coefficients are independent of t. The same Clifford anticommutation cancels the mixed slow-fast derivatives except for the slow derivative of the b-dependent coefficients in E_v. What remains is a first-order fast expression linear in p_t,t with bounded coefficients on the b-compact support. Its expectation on psi_L is O_L(1) by the raw bounds and the cutoff. The mixed expectation therefore tends to zero after division by sqrt(lambda). The slow square is nonnegative. Hence

    limsup_j ||E_v psi_L|| <= C/L.

The neutral square E_v²=omega N, omega>=sqrt(2)c, implies

    limsup_j ||(1-P) psi_L|| <= C'/L.

Adding the discarded norm and sending L to infinity *after* taking the limsup in j proves ||(1-P)psi|| ->0. The fast leakage is a norm statement. It is not a consequence of weak convergence, and it does not require an estimate on ||t² psi|| over the growing fast support.

## 4. Project the uncut equation for all sixteen spinors

The same section chi_b and projection P work for every v. Let c_j(b)=<chi_b,psi(b)> in the slow Clifford factor, using the even fast vacuum convention. P E_v=0. Project the exact uncut charge expression in §1:

    ||D_v^s(mu)c_j||
      <= ||D_v(lambda,mu) psi||
        + C (||psi|| + ||p_b psi||/sqrt(lambda)
                     +(mu/sqrt(lambda)) ||psi||)
      = o(mu)+O(1).

The slow derivative of the normalized section produces only a bounded bra. Move all t-polynomials in R^0 and R^1 onto that bra; their Gaussian moments are uniformly bounded in b. In the t p_b term it is enough to bound p_b psi itself. No second moment of psi has been assumed. Pairing with the Gaussian and integration by parts are legitimate for a smooth slice field with compact support in b,t at each j; the support is allowed to grow in t. The projection commutes with the slow Clifford factors since chi_b is even. Approximation for closed domains can be performed after the final core inequality; no unproved projection of a closed graph vector is used here.

Average the squared projected inequalities. Since mu tends to infinity and all sixteen use the same c_j,

    q_s(mu)(c_j)/mu² ->0.

But by the slow abelian oscillator form and |b|>=c,

    q_s(mu)(c_j) >= (mu² c²/2 - 6 mu) ||c_j||².

Thus ||c_j|| ->0. Together with the fast leakage, this gives ||psi|| ->0 in every chart. The finite squared partition implies ||g_j||² ->0, contradicting normalization. This closes Regime II and the annular bound in §1.

The decisive simplification relative to a general internal-block argument is that SU(2) has no nontrivial internal nonabelian block on the separated stratum. One can project every small charge onto one slow coefficient, not compare different projected profiles. No inverse of a moving internal operator, no assumption of a massless kernel and no induction on rank occurs here.

## 5. Uniform tail moment by a first-order IMS identity

Fix R>=R0. Use a real radial squared partition with inside piece supported in r<=2R and outer pieces supported in 2^k R<=r<=4(2^k R), k>=0. One construction is an inner bump positive on [0,1.5] in r/R, constant near zero and zero beyond 2; and outer bumps of r/(2^k R) supported in (1,4) and positive throughout [1.25,3]. Divide each by the square root of the sum of all squares. This yields bounded overlap and sum |grad chi|²<=C/R² (only dyadically adjacent pieces can overlap; the normalization is uniformly bounded away from zero).

For real scalar chi the charge commutator is its differentiated Clifford symbol, with squared norm exactly (1/2)|grad chi|² pointwise, by CAR and the unit spinor normalization. The cross terms cancel since sum chi grad chi=0. Thus on the core,

    sum_chi q_(h,1)(chi f)
        = q_(h,1)(f) + (1/2) integral sum_chi |grad chi|² |f|².

Each term on the left is nonnegative, and the annular lower bound applies to all outer pieces; when r>2R their squares sum to one. As r<=4*2^k R on the support of the kth piece, we obtain

    integral_{r>2R} r² |f|²
        <= (16/a) (q_(h,1)(f) + C/(2R²)||f||²)
        for every h>=1, R>=R0.

In particular the squared tail norm is <=(4/aR²)(q_(h,1)(f)+C/(2R²)||f||²). The constants are independent of h. Extend the inequality to the closure of the averaged gauge-invariant core form by form-norm approximation, an a.e.-convergent L² subsequence and Fatou. Transfer to a chosen closed operator realization still needs identification of that core closure with its graph. For the gauge- and torus-fixed selected-charge graph use the previous inequality q_(h,1)<=3||D_u(h,1)f||²/2, once its closed-domain binding holds.

## 6. Consequence for the uniqueness route and limits

Combine the estimate of §5 with [odd concentration](BMN_ODD_CONCENTRATION_2026_12_31.md) (uniform small-radius exclusion) and [local annular norm capture](BMN_SEPARATED_LEVEL_TWO_2026_12_31.md) (vanishing of the odd slow profile on fixed annuli). If all stated slice, parity, coercivity, domain and overlap identifications hold, a normalized odd sequence with selected charge norms tending to zero at h_j -> infinity is impossible: first choose the small and large radii to make the two tail norms uniformly small, then the fixed intervening annulus has norm tending to zero. Equivalently there is a uniform positive odd-charge gap for sufficiently large h in that invariant space. This is a conditional analytical synthesis, not an established native theorem.

The principal separate analytical obligation now is the index count at positive coupling, using the two normal vacuum lines. The massive odd gap and index two imply the even near-zero subspace has kernel dimension two, via self-adjoint graded spectral pairing. Together with the corrected separated line and cutoff dilates of two hypothetical massless kernel vectors, the three-vector Gram contradiction bounds the massless kernel dimension by one. The unconditional local FIXED52 existence theorem supplies the other inequality, subject to its independent replay and model audit. Neither uniqueness nor existence is newly qualified here.

Native obligations are unchanged: bind the literal massive core square, selected-charge coercivity and common graph; bind the fast neutral square, common projection, gauge and density rules; then prove the analytic localization/compactness estimates and the index. No new numerical contraction or Lean run is needed to reproduce this paper argument; the previous two checkpoints contain the exact gamma checks and their receipts. The present reduction deliberately uses only averaged forms on the full gauge-invariant core during localization, since chart cutoffs need not preserve the fixing torus. Taking fixed-h compact resolvent alone, dropping the Yukawa cancellation in Regime II, or assuming mu/sqrt(lambda)->0 would not suffice.

No changes to the source-recovery branch. No new claim of physical validity, general SU(N), or priority.
