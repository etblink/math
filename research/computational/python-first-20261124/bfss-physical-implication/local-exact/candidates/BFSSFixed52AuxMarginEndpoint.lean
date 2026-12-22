import diagnostics.BFSSFixed52CombinedEndpoint

/-! LOCAL CANDIDATE (not staged, not qualified). Weakest sufficient scalar statement for the
FIXED52 native existence endpoint within the current architecture.

The qualified G18HBD68E endpoint and BS weighted graph hold for every regulator ε > 0 with the
same constant `regulatedHardyConstant`, and BT's `normalized_weighted_energy_integral` holds
for every ε > 0. The regulated energy `literalA + ε² literalH` tends to `literalA` as ε → 0
whatever the real number `literalH` is. So the strict inequality
`regulatedHardyConstant * literalA < literalMass` already gives a nonzero kernel vector:
`literalH` needs no evaluation, enclosure or identification. With the qualified rational bound
on the constant, `66 * literalA < 25 * literalMass` suffices.

On the frozen reference values (C, not native) the slack `1 − (66/25)·A/M` is about 0.01135,
against 0.00445 for the ε = 1/4 margin used by BU/BW. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52AuxMarginEndpoint
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8AY FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSP3AuxRADC3OriginalPhysicalWeightedChargeGraph
open FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD35

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData

/-- G18HBD68E at an arbitrary regulator, with BT's literal quotient as the floor. -/
theorem literal_kernel_at {ε : ℝ} (hε : 0 < ε) :
    ∃ k : (H₀).domain, H₀ k = 0 ∧
      1 - regulatedHardyConstant *
          ((FCP.BFSSFixed52WeightedIntegral.literalA +
              ε ^ 2 * FCP.BFSSFixed52WeightedIntegral.literalH) /
            FCP.BFSSFixed52WeightedIntegral.literalMass) ≤
        ‖(k : P₀)‖ ^ 2 := by
  obtain ⟨k, hk, hfloor⟩ :=
    FCP.BFSSP3AuxHardyG18HBD68EIndependent.original_kernel_of_fixed_weighted_trial hε
      FCP.BFSSFixed52NativeEnergy.normalizedNativeInput
      FCP.BFSSFixed52CombinedEndpoint.normalized_native_input_unit
      (FCP.BFSSFixed52WeightedTrial.normalizedWeightedOutput hε)
      (FCP.BFSSFixed52WeightedTrial.normalized_weighted_graph hε)
      FCP.BFSSFixed52CombinedEndpoint.normalized_native_input_haar_fixed
  refine ⟨k, hk, ?_⟩
  rw [FCP.BFSSFixed52WeightedIntegral.normalized_weighted_energy_integral hε] at hfloor
  exact hfloor

/-- Pure real step: a strict gap at ε → 0 survives at some ε > 0, whatever `H` is. -/
theorem small_regulator_step (C A H M : ℝ) (hM : 0 < M) (hC : 0 ≤ C) (hA : C * A < M) :
    ∃ ε : ℝ, 0 < ε ∧ C * ((A + ε ^ 2 * H) / M) < 1 := by
  have hD0 : 0 < C * |H| + 1 := by positivity
  have hs0 : 0 < (M - C * A) / (2 * (C * |H| + 1)) := by
    apply div_pos <;> linarith
  refine ⟨Real.sqrt ((M - C * A) / (2 * (C * |H| + 1))), Real.sqrt_pos.mpr hs0, ?_⟩
  rw [Real.sq_sqrt hs0.le]
  generalize hs : (M - C * A) / (2 * (C * |H| + 1)) = s at hs0
  have hsD : s * (C * |H| + 1) = (M - C * A) / 2 := by
    rw [← hs]; field_simp
  have hCH : C * H ≤ C * |H| := mul_le_mul_of_nonneg_left (le_abs_self H) hC
  have h1 : s * (C * H) ≤ s * (C * |H|) := mul_le_mul_of_nonneg_left hCH hs0.le
  have hlt : C * (A + s * H) < M := by nlinarith
  rw [mul_div_assoc', div_lt_one hM]
  exact hlt

/-- Weakest sufficient statement: the true Hardy constant times `literalA` below `literalMass`.
No hypothesis on `literalH`. -/
theorem aux_margin_nonzero_kernel
    (hA : regulatedHardyConstant * FCP.BFSSFixed52WeightedIntegral.literalA <
      FCP.BFSSFixed52WeightedIntegral.literalMass) :
    ∃ k : (H₀).domain, H₀ k = 0 ∧ (k : P₀) ≠ 0 := by
  obtain ⟨ε, hε, hq⟩ := small_regulator_step regulatedHardyConstant
    FCP.BFSSFixed52WeightedIntegral.literalA FCP.BFSSFixed52WeightedIntegral.literalH
    FCP.BFSSFixed52WeightedIntegral.literalMass
    FCP.BFSSFixed52WeightedIntegral.literalMass_pos regulatedHardyConstant_nonneg hA
  obtain ⟨k, hk, hfloor⟩ := literal_kernel_at hε
  refine ⟨k, hk, ?_⟩
  intro h0
  rw [h0, norm_zero, zero_pow (by norm_num)] at hfloor
  linarith

/-- Rational form, using only the qualified bound `regulatedHardyConstant < 66/25`. -/
theorem aux_rational_margin_nonzero_kernel
    (hA : 66 * FCP.BFSSFixed52WeightedIntegral.literalA <
      25 * FCP.BFSSFixed52WeightedIntegral.literalMass) :
    ∃ k : (H₀).domain, H₀ k = 0 ∧ (k : P₀) ≠ 0 := by
  apply aux_margin_nonzero_kernel
  have hc := regulatedHardyConstant_lt_rational
  have hc0 := regulatedHardyConstant_nonneg
  have hM := FCP.BFSSFixed52WeightedIntegral.literalMass_pos
  rcases le_or_gt FCP.BFSSFixed52WeightedIntegral.literalA 0 with hA0 | hA0
  · nlinarith
  · nlinarith

/-- The ε = 1/4 margin used by BU/BW implies the auxiliary margin whenever `literalH ≥ 0`
(both are integrals of nonnegative functions; nonnegativity is not proved here, so this is
stated as a hypothesis). Records that the new statement is no stronger than the old one. -/
theorem quarter_margin_implies_aux
    (hH : 0 ≤ FCP.BFSSFixed52WeightedIntegral.literalH)
    (hmargin : 66 * (FCP.BFSSFixed52WeightedIntegral.literalA +
        FCP.BFSSFixed52WeightedIntegral.literalH / 16) <
      25 * FCP.BFSSFixed52WeightedIntegral.literalMass) :
    66 * FCP.BFSSFixed52WeightedIntegral.literalA <
      25 * FCP.BFSSFixed52WeightedIntegral.literalMass := by
  linarith

#print axioms literal_kernel_at
#print axioms small_regulator_step
#print axioms aux_margin_nonzero_kernel
#print axioms aux_rational_margin_nonzero_kernel
#print axioms quarter_margin_implies_aux

end
end FCP.BFSSFixed52AuxMarginEndpoint
