# Zero modes: scalar-family trial and rank-three angular Hardy correction

2026-12-29 Pacific. Baseline `6814978bc157d09c84d750ae24d4f507ac2d4f83` integrates the assistant's projected Hardy proof (L). This new note is A+C: mathematical derivations and exact rational arithmetic on frozen audited coefficients. No Lead Lean run, no fresh literal fermion contractions, no new qualification. The existence theorem remains open in Lean.

## 1. Why this route

The previous literal trial has A/M ≈ 0.374488, versus the new sufficient 20/47 ≈ 0.425532; the formal endpoint already exists (L). The cost of verifying the literal contractions, not the numerical margin, was the O5 bottleneck. Among the seven reconstructed families, five are scalar (mass, y, v, tau, beta) and two are colour-matrix-valued (t, nu). A trial shape that eliminates the latter two from the *certificate* changes the problem rather than merely loosening its accuracy. No new native timing or evidence of a total cost improvement yet.

## 2. Scalar-only formula on paper

Use s=‖X‖², original frozen homogeneous sections P_i, of degrees d_i, containing their manifest row coefficients with the existing normalization. Use a shared real scalar profile F_+ on the even part and F_- on the odd part, with independent mixtures of positive-width colour-sphere averaged Gaussian profiles. Set P_± = Σ_{i of parity ±} Σ_k c_{ik} s^k P_i and ψ=F_+P_+ + F_-P_-. All factors are rotation and gauge invariant (the P_i are equivariant fermion-valued sections); the resulting trial is fixed by both actions. This uses the polynomial and profile source identifications in [FINAL_ANALYTICAL_AUDIT](../computational/python-first-20261124/bfss-physical-implication/local-exact/FINAL_ANALYTICAL_AUDIT.md). Polynomial-times-Gaussian uniform decay, including derivatives, gives graph admissibility by the same radial-cutoff argument. These changed trial definitions are not the qualified literal FIXED52 trial.

For the literal weighted integration-by-parts identity let A_de=Σ_α T_{αd}T_{αe} and R_e=Σ_d X_d A_de−16X_e. CAR gives A_de+A_ed=32δ_de, thus R_e is skew-adjoint and Σ_e X_e R_e=0. In Re⟨ψ,R_e ∂_eψ⟩, the profile derivative term is F ∂_eF Re⟨P,R_eP⟩=0 within a parity, and derivatives of s^k multiplying P_i make zero contribution by the radial contraction. Cross-parity terms integrate to zero by X↦−X (including derivative sign). This removes t and leaves the original beta scalar correction with its original coefficient −1/8. No assumption that an individual off-diagonal t pairing vanishes.

For a single parity the sum of the pure-profile and mixed ordinary gradient terms obeys
```
∫ s [|∇F|² ‖P‖² + F∇F·∇‖P‖²]
  = −∫ ‖P‖² [s F ΔF + 2 F X·∇F].
```
Schwartz decay makes the boundary term zero. This is valid for profile mixtures, including signed coefficients. The residual polynomial derivative Gram for s^k P_i, s^h P_j is
```
s^(k+h) τ_ij + (4kh+2k d_j+2h d_i) s^(k+h−1) M_ij.
```
At k=h=0 interpret the second term as zero. Euler's identity proves this for homogeneous P_i. Cross-parity kinetic terms vanish. Thus nu is eliminated without reconstructing it.

For a component width a>0 and shared b>0, A_n=aI−(a−b)nnᵀ (colour matrix), F_n=exp(−X·A_nX/2), acting on nine spatial columns. Then
```
∇F_n=−A_n X F_n
ΔF_n=[X·A_n²X−9(2a+b)]F_n
A_n²=(a+b)A_n−abI.
```
The trace is 9(2a+b); an initial incorrect trace guess was rejected by the original seven-family comparison. Use the average of the left and right Gaussian derivative formula in the symmetric mass block. Existing rational Gaussian moments integrate the extra mass factors. Gamma/potential interference y and v, potential uM, and original common scale t=s_dilation³ remain as in [profile variation](FIXED52_PROFILE_VARIATION_2026_12_29.md). Increase only the scalar moment order: the new max polynomial degree 16 is from scalar s^k multiplication; no new higher-degree *fermion* coefficient contractions are called for.

## 3. Fixed rational witness and negative searches

Best retained finite trial: `scalar-family-20261229/mixture16.json`, choose lowest exact ratio in scan. Sections use labels (original width, degree), radial powers and rational c in the ordered basis, without extra degree rescaling. There are 104 generators in the radially enriched basis, exact polynomial rank 74 in the original row representation (do not interpret 104 as independent). The four transverse widths in order primary even/odd, secondary even/odd are 151/50, 147/50, 87/20, 87/20; all longitudinal widths 29/20. Shared profiles are primary plus mixture coefficient times secondary: even 4860707/50000000, odd −748277/5000000. Common physical dilation 92306029/100000000. The canonical section coefficients are all in the JSON; no empirical optimization premise is needed once they are frozen.

Exact positive mass and ratio on inherited data:
```
A/M ≈ 0.42802990081263265
20/47 < A/M < 3/7.
```
The full exact rational value is in the witness. The old projected cutoff fails, including at the exact (irrational) old constant reciprocal ≈0.426721. Independent summation of all seven inherited families gives the **same rational**; reversing odd parity gives ratio ≈584.449484. These are checks of integration and trial design, not new source coefficient evaluations. Both parity components are essential; no claim about global optimality.

Retain negative search records: radial isotropic 3.41036, single common anisotropic 1.18190, single profile with radial enrichment degree 8 0.823207, degree 14 0.470878, parity-specific profiles degree 16 0.430757; two-component common profiles per parity degree 14 0.429351, degree 16 0.428030, alternative secondary widths 0.429031. A second component may have negative coefficient; positivity of the profile is not assumed. Floating eigensolvers proposed vectors; fixed rational evaluation is decisive, and scan outcomes do not bound unsearched families.

## 4. Sharpen the projected Hardy cutoff analytically

Reuse all of [ProjectedHardy](../zero-modes-claude-hardy-20261229/lean/ProjectedHardy.lean), except the bound on the cutoff term c. With the same highest-spinor combination f of a gauge-invariant covariant smooth column η, write r²=‖X‖², w=(r²+ε²)⁻¹, y=Σ_A X_(8,A)²/r² outside r=0. Set a=∫w‖f‖², e=coreForm(f), I₀=∫w²r²‖f‖²≤a. The existing diagonal identity is d=2a+c. Its charge derivative part still gives d≤2S√(ea) with S=5/14+1/√7 using the HBD59 ninth-axis moment and three-group pairing.

Use [ProjectedNorms](../zero-modes-claude-hardy-20261229/lean/ProjectedNorms.lean) `xi_point`, `tau_point` and the decomposition of the pairing by real orthogonal P_g. Apply Cauchy–Schwarz **pointwise before integrating** to the projected Xi and tau lists. Their squared norms are respectively (d_g/2)r²‖f‖² and ((1−y)a_g+y b_g)r²‖f‖²/(2·112²), with ranks d=(6,8,2) and (a_g,b_g)=(486,0),(488,128),(2,128). Including factor 2 of the cutoff correction gives
```
|c| ≤ ∫ w²r² ‖f‖² h(y),
h(y) = (Σ_g √[d_g((1−y)a_g+y b_g)])/112.
```
This continuous nonnegative function is concave on [0,1]. The old h(1/9)=√2 S bound uses only the first moment. Do not replace the distribution of y by its mean: use its variance.

### 4a. Angular averaging for a true column (not an arbitrary highest-weight function)

For a unit spatial direction n define y_n=‖Xᵀn‖²/r² and let T_n be the Gram of the 16 columns after multiplication by (w²r² h(y_n))^(1/2). The multiplier is bounded at fixed ε>0, so the observation is bounded and all integrals exist. For n=e8, every star-plane half-turn (i,8), i≠8, fixes y_e8 (it preserves the *unoriented* axis). The column's covariance under that turn and the unitarity of its fibre action show the Gram commutes with each half-spin matrix. Reuse HBD68B `column_norm_sq_of_half_turns` and its `complex_star_commutant_scalar` donor, not a new representation classification: the eight star Clifford generators act irreducibly by their matrix commutant. Hence T_e8 is scalar. Equivalently the 256 products of eight anticommuting skew gamma_i gamma_8 form a basis of complex M16, by trace orthogonality.

Proper rotations generated by star planes take e8 to any unit n. Their original paired action exists, preserves volume and fibre norm, and transforms the spin coefficient by a unitary spin matrix; covariance of η yields T_n conjugate to T_e8 (inverse convention merely changes the chosen rotation). Thus T_n=T_e8 and the scalar pairing for f=Σ_a v_a η_a is independent of n. Average with the uniform probability measure on S^8. No measurable choice of lift to the paired group is needed: the function of n integrated is directly measurable, and its equality to the axis value is pointwise. Tonelli yields
```
∫ w²r² ‖f‖² h(y_e8)
  = ∫ w²r² ‖f‖² E_n h(y_n).
```
At r=0 define y_n=0, since w²r²=0. HBD46 `PairedSmoothColumnIntertwines` quantifies over all paired group elements, and its half-turn pointwise donor provides the hypotheses of HBD68B. A finite word of real plane rotations plus the original action law suffices; no conventional Spin(9) identification. No assumption that the individual f has invariant pointwise density.

### 4b. Rank at most three forces a better bound

For r>0 the 9×9 normalized real positive Gram XXᵀ/r² (with X a 9×3 matrix) has trace one and rank at most three. Diagonalize and rotate the spherical direction. If λ=(λ₁,λ₂,λ₃,0,…,0), padding with zero, the expectation E h(Σ λ_i n_i²) is symmetric and concave in the first three λ's. Average over their six permutations. Jensen gives its maximum at (1/3,1/3,1/3,0,…,0). No interchange of supremum and integral and no lower bound on individual singular values. Thus
```
E h(y_n) ≤ c* = E h(U/3),    U=n₁²+n₂²+n₃².
```
For a uniform unit n in R⁹, obtain n by normalizing a standard Gaussian. The two independent sums of respectively 3 and 6 squares give U~Beta(3/2,3); its normalized density is (105/16)√u (1-u)². With u=t², c*=(105/8)∫₀¹ t²(1−t²)² h(t²/3) dt.

### 4c. Exact rational bound (no floating quadrature premise)

`angular_bound.py` partitions t∈[0,1] into 64 equal rational bins. For each bin compute probability p and unnormalized first moment of y=t²/3 by integrating three monomials exactly; apply concavity within the bin, so the contribution is ≤p h(E[y|bin]). Bound each square root upward by rational integer square root, then round the rational total up. All weights sum to one and the overall first moment is 1/9, both checked exactly. This proves the scalar bound c*≤648239/625000=1.0371824, subject to the analytical integral reduction. Combine S<183777/250000 (by squaring) with 2−c*>0:
```
2a ≤ 2S√(ea)+c* a
K ≤ (2 S_up/(2−c_up))² = 93816627025/40235144569
  ≈ 2.3317084611 < 7/3.
```
For a=0 trivial, otherwise divide by √a and square. The previous compression to individual column energies, second-charge graph approximation and generic weighted range endpoint are unchanged except the constant. Reuse the generic `bound_of_near`, HBD58, and RD1A rather than asserting the old fixed-constant wrapper already proves this. With this constant the sufficient regulator-free inequality is 7A<3M. The new degree-16 trial has **conditional** squared kernel projection lower bound 1−(7/3)A/M≈0.00126356; for an actual strictly positive regulator choose sufficiently small ε using finite unweighted E, as in `small_regulator`. No E evaluation required for this strict existence endpoint. The previous original trial still has much larger margins; this alternative is about eliminating the two tensor coefficient families, not maximizing overlap.

## 5. Reproduction

Inputs at baseline, from repository root:
```sh
DATA=research/computational/python-first-20261124/bfss-physical-implication/local-exact
W=research/zero-modes-20261223/scalar-family-20261229
git hash-object "$DATA/audit_mgf_integral.py" # 33ad0c17c119cc5ff61d15b29ff503a47da35541
# The donor itself checks manifest, reconstruction and archived aggregate blob hashes.
python "$W/verify_five.py" "$DATA" "$W/mixture16.json" /tmp/five_check.json
python "$W/verify_mixture.py" "$DATA" "$W/mixture16.json" /tmp/mixture16_check.json
cmp /tmp/five_check.json "$W/five_check.json"
cmp /tmp/mixture16_check.json "$W/mixture16_check.json"
python "$W/angular_bound.py"
```
The fifth-family replay is fixed rational arithmetic, not a search. Both exact integration scripts reuse the pinned MGF engine (the second uses all seven records), so independence is of algebra and summation, not of source reconstruction. The scalar angular check is a separate standard-library calculation. Optional searches use NumPy/SciPy and BLAS, so final proposed rational coefficients may vary by machine; the frozen witness is authoritative. See the companion README for replay of negative searches. No archive artifacts needed for these numerical/exact computations; formal literal-source binding remains separate.

## 6. Next work, narrowly

1. Independently examine §4 against the literal coefficient/sign/rotation action and generic HBD68B observation; try to falsify it. Formalize the rank-three angular correction and rational 7/3 endpoint on the existing covariant column, reusing the generic graph/range transfer. If sphere integration is expensive in Lean, isolate it as the only analytical lemma or use a rational polynomial majorant verified against finitely many even sphere moments. Never silently assume spherical averaging for a single noninvariant state.
2. Formalize the scalar-family cancellation and radial derivative identity generically, bind against the literal weighted charge with the actual changed trial. Build the precise required scalar certificate list (five families), distinguish inherited A+C values from native Lean identity evidence. Assess actual contraction/reconstruction costs versus original fixed 52 trial with 47/20; do not launch a full O5 job solely based on this note. The full seven-family independent sum is only a regression comparison.
3. Preserve all negative results and exact dependencies. No gate or priority claim. The question we are addressing is existence of a nonzero normalizable zero-energy eigenvector; neither spectral accumulation at zero nor a conditional ratio is that theorem.


## December 29 — angular endpoint now in local Lean (L)

[Assistant report](../zero-modes-claude-angular-20261229/ANGULAR_HARDY_LEAN_2026_12_29.md), exact commit `1bebdddbdd5dcea2e63b4ba28ea21ae8e9eb8b35`, parent baseline `f7187e8fdf19c1dea65e3c835f19b2e83a6a71b8`. Four Lean source SHA-256 digests independently match the reported receipt. Assistant reports local strict compile, leanchecker exit 0, 19 standard-axiom roots, ten rejected controls; final replay reused 511 donors. The transitive source closure is reported complete (521 non-Mathlib modules). No independent Lead Lean run. `AngularEndpoint.kernel_of_seven_thirds` is conditional on a normalized Haar-fixed original charge-domain trial with the actual weighted graph identity at every positive regulator, M>0, and 7A<3M; no source evaluation or changed trial binding. Transfer now parametric in `ColumnBound κ` and nonnegative κ. The cubic and finite moment donor avoid sphere measure. No Q change, and no zero mode established by this result alone.


Follow-up: [Sharper pointwise Hardy and 41-row scalar trial](SHARPER_HARDY_AND_REDUCED_TRIAL_2026_12_29.md) (A+C). The proposed 23/10 target needs only a first-moment affine majorant after an exact rank-two block-factorization check; new trial sources still unbound.
