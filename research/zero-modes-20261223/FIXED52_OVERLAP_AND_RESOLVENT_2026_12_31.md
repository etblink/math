# The FIXED52 trial has positive squared overlap with the zero-energy subspace

December 31, 2026 Pacific. Lead analytical deduction (A) and exact rational checks (C) from local Lean inputs. Source baseline [828a2071](https://github.com/etblink/math/tree/828a207158a427f4c0173461b4e7d7f538e84b8b). No new Lean compilation or qualification. Independent scrutiny is still needed.

Let H be the relative paired SU(2) Hamiltonian from [the model reading](FIXED52_LOCAL_EXISTENCE_2026_12_31.md), ψ the literal unit FIXED52 trial and P the orthogonal projection onto ker H. I obtain

    p = ‖Pψ‖² > 1397/10000.

This concerns the spectral weight of one specified vector at zero. It gives a particular unit zero mode Pψ/√p with squared inner product p against ψ, without determining the dimension of the kernel. The estimate of p is a lower bound. Section 4 below also identifies p as a coefficient in the low-energy resolvent of this trial.

## 1. Why the projection matters

[Fixed52End](../zero-modes-claude-angular-20261230/lean/Fixed52End.lean) asserts existence of a nonzero vector in the operator domain annihilated by H. The intermediate statement ∃ k ∈ ker H, ‖k‖² ≥ b cannot on its own certify an overlap. With H = diag(0,1) and ψ the second unit vector, sufficiently large scaling of the first vector gives that statement for any finite b while p = 0.

The information we need occurs inside [RD0, kernel_member_of_range_pairing](../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSRD0RangeDuality.lean). Write ψ = r + k in the orthogonal decomposition for the **closure** of ran H and its orthogonal complement. A bound

    |⟨ψ,Hu⟩|² ≤ c ‖Hu‖²   for every u in D(H)

extends by continuity to r. Hence ‖r‖⁴ ≤ c ‖r‖² and ‖r‖² ≤ c for c ≥ 0, including r = 0. Orthogonality of k to ran H puts k in D(H*) with H^* k = 0. Self-adjointness then gives k ∈ D(H) and Hk = 0. The reverse inclusion follows by symmetry. Thus k = Pψ and p ≥ 1−c. No closed range, gap or inverse at zero is assumed.

## 2. Check the operators and normalization

Use T for the closed physical charge column, J for the rotation Haar projection and zε for the weighted output on ψ at ε > 0. These are distinct from P.

- [CombinedEndpoint](../computational/python-first-20261124/bfss-physical-implication/local-exact/candidates/BFSSFixed52CombinedEndpoint.lean) proves unit norm and Haar fixedness for the same native input. [68E](../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD68EWeightedRangeEndpoint.lean) supplies the contractive symmetric reducing projection on the physical space. Thus v = Ju belongs to D(H), Hv = JHu and ⟨ψ,Hu⟩ = ⟨ψ,Hv⟩. Only v has to obey the singlet hypothesis.
- [RD1A](../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSRD1AOriginalWeightedRange.lean), specifically `original_weighted_range_pairing`, uses the weak form and weighted graph to give |⟨ψ,Hv⟩| = |⟨zε,y⟩|/16 where y is the reciprocal-weighted Tv. This needs ψ in the charge domain. It does not require applying H to ψ.
- [AngularEndpoint.aggregate](../zero-modes-claude-angular-20261229/lean/AngularEndpoint.lean) takes any valid column constant K to ‖y‖² ≤ 16 K ‖Hv‖². Squaring the factor 1/16 and applying Cauchy–Schwarz gives c = K ‖zε‖²/16 since ‖Hv‖ ≤ ‖Hu‖.
- [WeightedIntegral.normalized_weighted_energy_integral](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52WeightedIntegral.lean) gives ‖zε‖²/16 = (literalA + ε² literalH)/literalMass for every ε > 0. The weighted graph premise is [normalized_weighted_graph](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52WeightedTrial.lean) at the same ε.

[LiteralBoundary](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52LiteralBoundary.lean) identifies the three integrals at the seed. Apply [NativeLiteralMargin](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52NativeLiteralMargin.lean) with N = 1 and the same seven inputs as Fixed52End. Mass needs mass alone, ordinary energy needs mass, Yukawa, τ and ν, and auxiliary energy needs all seven including t, β and v. [TrialMargin](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52TrialMargin.lean) identifies the results with the same positive Gaussian scale times Mq, Hq and Aq. The common scale cancels. In particular

    p ≥ 1 − K (Aq + ε² Hq)/Mq.

For K = 66/25 and ε = 1/4 the right side is about 0.00444954, greater than 1/225. This already resolves the qualitative overlap question analytically with the BW inputs. I checked equality of all three rational totals against the distinct [ScalarMargin](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52ScalarMargin.lean) definitions and quarter floor. For the local K = 23/10, taking the limit on the scalar right side gives about 0.138678. These bounds concern one fixed projection for all regulators.

## 3. A better bound at one positive regulator

The sharper route adds donors outside the author's Fixed52End replay. In [SharpHardy.column_hardy2](../zero-modes-claude-reduced-20261229/lean/SharpHardy.lean) stop at `hmix`, before `absorb2` rounds the cutoff constant. For nonnegative a and e on the top spinor combination it gives

    2a ≤ 2 S √(ea) + cap2 a.

The four affine terms evaluated at the known mean s/r = 1/9 give exactly

    cap2 = aff(1,1/9)/112 = 5460479278593/5301606352000 < 2.

This evaluation uses linearity in the two squared coordinates. [AngularScalar.S_lt'](../zero-modes-claude-angular-20261229/lean/AngularScalar.lean) gives S < 183777/250000. For a > 0 divide by (2−cap2)√a and square. The case a = 0 is immediate. Consequently a ≤ K₀ e with

    (2·(183777/250000)/(2−cap2))² < K₀ = 5743/2500 = 2.2972.

As in the last lines of `column_hardy2`, the reciprocal norm and energy for the top combination are each the corresponding column value times the same positive sum of spinor squares. Cancel it and use `originalBasisEnergy`. This gives the required column bound at K₀ on paper, uniformly in ε. The existing Lean root states 23/10.

At **ε = 1/64**, direct rational substitution gives

    0.139703101420 ≤ 1 − (5743/2500)(Aq + Hq/4096)/Mq < 0.139703101421.

The cushion over 0.1397 is only about 0.00000310. Using ε = 1/32 with K₀, using 23/10 even in the limit, or using ε in place of ε² each loses that target. Rounding cap2 to 1.03 too early also loses the displayed proof of K₀. None of these controls rules out a larger true overlap.

[Arithmetic code](check_fixed52_overlap.py) and [output](fixed52_overlap_scalars.json). From the repository root run

```sh
python -I research/zero-modes-20261223/check_bw_margin.py
python -I research/zero-modes-20261223/check_fixed52_overlap.py
```

The first checks the chunk sums. The second pins four sources, reads the rational totals, and checks the hand-transcribed affine evaluation and bounds with fractions. Neither evaluates a physical integral or checks a Lean proof.

## 4. A resolvent witness for this noncompact trial

For μ > 0 set Fμ = μ(H+μI)⁻¹. Positivity and self-adjointness give 0 ≤ Fμ ≤ I. This operator fixes ker H, and Fμ Hu = μ(I−Fμ)u tends to zero for u ∈ D(H). Density of ran H in its closure and uniform contractivity therefore give strong convergence to P. In particular

    ⟨ψ,Fμ ψ⟩ ≥ p   and   lim_{μ↓0} ⟨ψ,Fμ ψ⟩ = p > 0.1397.

This limit follows without a rate. A single positive value at fixed μ could also arise from positive spectrum.

For a rate I use the earlier analytical [compact-probe estimate (5)](RIEMANN_REUSE_AND_LOG_SPECTRAL_MOMENT_2026_12_29.md), with its [cutoff hypotheses](LOCAL_RESOLVENT_2026_12_29.md) and its original K = 66/25. The literal ψ is not compactly supported. [NativeTrialSchwartz](../computational/python-first-20261124/bfss-physical-implication/local-exact/BFSSFixed52NativeTrialSchwartz.lean) gives a Schwartz representative before normalization, so B = ‖ |X| ψ ‖ is finite. No numerical value of B is used.

Write t = log(1/μ) ≥ 8 in the project's normalization. Choose a = exp(t/4). Then log(1/(a√μ)) = t/4 ≥ 2. With Mₐ the indicator of the ball and Eμ = Fμ−P, apply (5) to the inner part, and 0 ≤ Eμ ≤ I to the tail. Radial truncation preserves the singlet condition. By the triangle inequality

    ‖Eμ^(1/2) ψ‖ ≤ 4C/t + B exp(−t/4),
    0 ≤ ⟨ψ,Fμ ψ⟩ − p ≤ 32 C²/t² + 2 B² exp(−t/2),

where C is the constant in (5). This avoids ignoring the cross term. Integrating from t = T ≥ 8 to infinity bounds the positive-energy remainder by 32 C²/T + 4 B² exp(−T/2). Thus as δ ↓ 0,

    ∫ from δ to exp(−T) of ⟨ψ,Fμ ψ⟩ dμ/μ
       = p log(exp(−T)/δ) + Rδ,    0 ≤ Rδ ≤ 32 C²/T + 4 B² exp(−T/2).

This coefficient belongs to the spectral measure of the literal trial. The bounded remainder relies on (5). Neither the overlap proof nor the strong limit relies on it. No global trace, analytic continuation, Riemann-zero correspondence, uniqueness, spectral gap or physical validation follows.

## Most economical next formal step

Expose RD0's actual decomposition in a separate lemma, retaining ψ−k ∈ closure(ran H) together with Hk = 0 and the norm floor. Test the BW quarter floor first. This directly ties the witness to ψ and avoids adding sharper Hardy donors to the existence replay. Then the tighter finite-regulator option needs the scalar change in §3 and the generic aggregate adapter. Preserve the current existence root and replay unchanged.
