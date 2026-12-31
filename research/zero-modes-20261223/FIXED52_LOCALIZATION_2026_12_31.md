# FIXED52 localization from the mass records

December 31, 2026 Pacific. **A+C**. This is an analytical envelope with exact rational computation from the same literal trial. No new Lean proof or qualification.

Let ψ be the unit original FIXED52 trial in the relative paired SU(2) physical Hilbert space, and let r = ‖X‖ on its 27-dimensional real bosonic configuration space. Let T(U) be the probability of r² > U in ψ.

The new bound is

    T(U) ≤ min(1, D exp(−87U/80)),   D < 44·10^18.

The prefactor is crude because of absolute values across all section pairs. The rapid Gaussian decrease still makes the bound useful.

| Quantity | Conservative bound |
| --- | --- |
| Trial probability outside r = 7 | < 1/3000 |
| Trial probability outside r = 8 | < 3/10^11 |
| Second moment ‖rψ‖² | < 43 |

It uses only the mass family and its existing integrated mass. The estimates are about the literal normalization of the research Hamiltonian. The radii are in configuration-space norm units. They are not measured spatial distances in a physical world.

## 1. Source and pointwise estimate

Use [GaussianProfile.gaussianProfile_le](../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSFixed52GaussianProfile.lean), whose two profiles are nonnegative sphere integrals bounded by exp(−29s/40) where s = r², and [MassBridge.norm_sq_expand](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52MassBridge.lean). The latter expresses the unnormalized trial's squared norm as a sum over all ordered section pairs of profile products times their row-pair polynomial. `native_s` identifies the Gram trace with the native sum of squared coordinates, which is r² for the Euclidean norm. The [local mass theorem O5_mass_all](../zero-modes-claude-mixed-20261230/lean/MixedRecords.lean) supplies the exact frozen polynomial at the literal seed with N = 1.

The definitions [massPair and keyPoly](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52MassBridge.lean) and [rowsContribs](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52TrialAssembly.lean) show that a scalar mass record is used with its given coefficient and no extra multiplier. The list stores unordered pairs once; both orders appear in the norm. The diagonal has multiplicity one.

The Gram matrix G = XᵀX is positive semidefinite, with eigenvalues λ₁,λ₂,λ₃ ≥ 0. By [GramInvariants](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52GramInvariants.lean),

    s = λ₁ + λ₂ + λ₃,   u = Σᵢ<ⱼ λᵢλⱼ,   v = λ₁λ₂λ₃.

The sum-of-squares inequality and AM–GM give 0 ≤ u ≤ s²/3 and 0 ≤ v ≤ s³/27. No rank lower bound is needed. Every literal mass monomial c sⁱuˡvⁿ therefore has absolute value at most |c|s^(i+2l+3n)/(3ˡ27ⁿ). With multiplicity m = 1 or 2, accumulate the nonnegative coefficients

    Cₖ = Σ_(i+2l+3n=k) m |c| / (3ˡ27ⁿ),   k = 1,...,8.

Both profiles have the common lower width b = 29/20. Their product is bounded by exp(−bs). The unnormalized density is bounded everywhere by exp(−bs) Σₖ Cₖ sᵏ. This is a pointwise upper bound even where the literal trial has cancellations.

## 2. Exact integration of the envelope

The literal mass from [NativeLiteralMargin](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52NativeLiteralMargin.lean) and [TrialMargin](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52TrialMargin.lean) is

    M = π^(27/2) b^(−1/2) Mq,   Mq > 0,

using the same `gaussianCommonScale` as the integrated trial. For t > 0 the isotropic Gaussian moment on ℝ²⁷ is

    ∫ sᵏ exp(−ts) dX = π^(27/2) t^(−27/2−k) (27/2)ₖ,

where (a)ₖ = a(a+1)...(a+k−1), with (a)₀ = 1. This follows from polar coordinates and the gamma recurrence, or repeated derivatives of the isotropic Gaussian integral. The Euclidean volume is the same as in [GaussianVolume](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52GaussianVolume.lean).

For s > U, bound exp(−bs) by exp(−(b−t)U) exp(−ts). Choose t = b/4. Then b−t = 87/80, and all factors of sqrt(b) and π cancel against the literal mass. After dividing by M the prefactor is the rational

    D = (Σₖ Cₖ (27/2)ₖ 2^(27+2k) b^(−13−k)) / Mq.

[Exact script](check_fixed52_localization.py) and [actual receipt](fixed52_localization_scalars.json) establish D < 44·10^18. At U = 42, 49, 64 I used the positive 100-term Taylor polynomial (through degree 100) of exp(87U/80) as a lower bound on the denominator. No numerical transcendental value is required. These give T(42) < 2/3, T(49) < 1/3000, and T(64) < 3/10^11. The rounded displays in the receipt are approximately 0.6412, 0.00031691, and 2.61·10^−11, respectively. These are upper bounds, not computed actual probabilities.

For the moment use the layer-cake identity and the upper bound on T, splitting at U = 42:

    ‖rψ‖² = ∫₀^∞ T(U) dU ≤ 42 + D exp(−(87/80)·42)/(87/80)
        < 42 + (2/3)/(87/80) < 43.

Integrating the raw absolute envelope over all radii with an extra r² would be much weaker. Here probability normalization bounds the inner contribution. The new moment bound requires no derivative families and no new Gaussian-orientation requests.

## 3. From the trial to a localized actual zero mode

Let P be the orthogonal projection onto ker H₀. Use the previous [overlap reading](FIXED52_OVERLAP_AND_RESOLVENT_2026_12_31.md): p = ‖Pψ‖² > 1/225 already using the BW quarter constant, and p > 1397/10000 with the refined local Hardy argument. These are analytical deductions from the local existence chain, pending independent Lean review. Set κ = Pψ/√p, so κ is a particular normalized zero-energy eigenvector, not a trial approximation.

Write M_R for multiplication by the ball indicator, a contraction preserving the physical gauge condition. Since |⟨ψ,κ⟩| = √p, Cauchy–Schwarz on the two parts yields

    √p ≤ ‖M_R ψ‖ ‖M_R κ‖ + ‖(1−M_R)ψ‖ ‖(1−M_R)κ‖
        ≤ ‖M_R κ‖ + √T(R²).

The boundary sphere has zero Lebesgue measure, so strict or non-strict radius gives the same L² norm. The exact scalar enclosures in the script give the following **lower bounds**, under the two respective overlap estimates.

| Ball | BW quarter floor alone | Refined Hardy floor |
| --- | ---: | ---: |
| r ≤ 7 | > 0.23% | > 12.6% |
| r ≤ 8 | > 0.444% | > 13.969% |

These bounds concern the mass of κ inside the given ball, not all zero modes, and say nothing about its mass outside a ball beyond the complementary trivial upper bound. A numerical solver can use the inequalities as finite-domain benchmarks if it establishes convergence to this particular projected state in the same Hilbert space. They do not make a numerical finite-box kernel a BFSS zero mode.

## 4. Explicit error coefficient for the resolvent note

The [previous resolvent estimate](FIXED52_OVERLAP_AND_RESOLVENT_2026_12_31.md) used the unknown finite B² = ‖rψ‖². We now have B² < 43 from section 2. In the earlier notation with t = log(1/μ) ≥ 8, Fμ = μ(H₀+μ)⁻¹, and C from [the compact-probe estimate (5)](RIEMANN_REUSE_AND_LOG_SPECTRAL_MOMENT_2026_12_29.md),

    0 ≤ ⟨ψ,Fμψ⟩ − p ≤ 32 C²/t² + 86 exp(−t/2).

There is a tighter option using the new exponential tail. Choose radius a = √t. For t ≥ 8, S = log(1/(a√μ)) = (t−log t)/2 ≥ 2. Radial truncation preserves the rotation singlet condition. Apply (5) to the inner part and the positive contraction Fμ−P to the outer part. Then

    0 ≤ ⟨ψ,Fμψ⟩ − p
        ≤ [2C/(t−log t) + √D exp(−87t/160)]².

For t ≥ 64, log t/t ≤ log(64)/64 < 5/64, so the positive-energy remainder of the logarithmic resolvent integral from t = T ≥ 64 to infinity is bounded by

    32768 C²/(3481 T) + (160D/87) exp(−87T/80).

Use (a+b)² ≤ 2a²+2b² and integrate termwise. Take D < 44·10^18 if desired. This is quantitative control of the earlier spectral-measure logarithmic transform. It relies on the prior analytic compact-probe inequality. The localization results in §3 do not rely on that resolvent inequality. No global spectral zeta or Riemann-zero correspondence follows.

## Reproduction and limits

The script checks 11 Git blob IDs and the complete mass list of 136 unordered (256 ordered) section pairs. It counts 348 coefficients, including three integers without explicit denominators. I initially matched only coefficients written with a slash; that omitted three entries. The final parser verifies the entire record body, checks count, multiplicities, exponents, homogeneity and zero Gram power, and rejects an omitted integer, wrong Gram power and repeated pair. The receipt is from the corrected run.

From the repository root:

```sh
python -I research/zero-modes-20261223/check_fixed52_localization.py
```

No actual BFSS integral is numerically evaluated by the script. The bounds use already established local mass/source identities and analytic Gaussian inequalities. The quarter projection, stronger projection candidates, and all localization estimates need independent review. These steps are additive and preserve the ongoing author replay.
