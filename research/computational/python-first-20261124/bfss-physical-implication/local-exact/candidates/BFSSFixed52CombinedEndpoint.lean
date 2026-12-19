import diagnostics.Fixed52ExchangeChunks.WeightedIntegral
import diagnostics.BFSSFixed52HaarAudit
import diagnostics.P3AuxHardyG18HBD68EWeightedRangeEndpointAudit

/-! PROOF CANDIDATE (FIXED52-BU): source-reviewed against the donor statements on main
at 63b7ae5785cb12dc1b8cda4a5dd83059bca07221, not elaborated or kernel replayed.
Keep outside the qualified import closure until a strict replay.

Combine the qualified BT, AL and G18HBD68E consumers on the same literal normalized
trial. The only premise left open is the strict literal scalar margin. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52CombinedEndpoint
noncomputable section

open OAI OAI.BFSSQuantum
open FCP.BFSSFixed52 FCP.BFSSFixed52Independent
open FCP.BFSSFixed52DomainAdapter FCP.BFSSFixed52WeakPairing FCP.BFSSFixed52NativeEnergy
open FCP.BFSSFixed52WeightedTrial FCP.BFSSFixed52WeightedIntegral
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD35
open FCP.BFSSP3AuxHardyG18HBD68EIndependent

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData

private theorem quarter_pos : (0 : ℝ) < 1 / 4 := by norm_num

/-- The BQ native input has unit norm in the physical space. -/
theorem normalized_native_input_unit :
    ‖((normalizedNativeInput :
        (originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData).domain) : P₀)‖ = 1 := by
  show ‖normalizedPhysicalTrial‖ = 1
  first
    | exact normalized_fixed52_native_unit.2
    | (rw [← Submodule.coe_norm]; exact normalized_fixed52_native_unit.2)
    | simpa using normalized_fixed52_native_unit.2

/-- AL fixedness, read on the same physical vector that BQ and BS use. -/
theorem normalized_native_input_haar_fixed :
    pairedRotationHaarProjection
        (((normalizedNativeInput :
          (originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData).domain) : P₀) :
          FullL2 2) =
      (((normalizedNativeInput :
          (originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData).domain) : P₀) :
          FullL2 2) := by
  show pairedRotationHaarProjection normalizedFixed52HilbertTrial = normalizedFixed52HilbertTrial
  exact normalized_fixed52_haar_fixed

/-- G18HBD68E applied to the literal trial and BS weighted output at regulator 1/4. -/
theorem quarter_weighted_kernel :
    ∃ k : (H₀).domain, H₀ k = 0 ∧
      1 - regulatedHardyConstant * (‖normalizedWeightedOutput quarter_pos‖ ^ 2 / 16) ≤
        ‖(k : P₀)‖ ^ 2 :=
  original_kernel_of_fixed_weighted_trial quarter_pos normalizedNativeInput
    normalized_native_input_unit (normalizedWeightedOutput quarter_pos)
    (normalized_weighted_graph quarter_pos) normalized_native_input_haar_fixed

/-- With BT's literal integrals, the kernel floor is the literal quotient. -/
theorem quarter_literal_kernel :
    ∃ k : (H₀).domain, H₀ k = 0 ∧
      1 - regulatedHardyConstant * ((literalA + literalH / 16) / literalMass) ≤
        ‖(k : P₀)‖ ^ 2 := by
  obtain ⟨k, hk, hfloor⟩ := quarter_weighted_kernel
  refine ⟨k, hk, ?_⟩
  have hq := normalized_weighted_energy_integral quarter_pos
  have hsq : ((1 : ℝ) / 4) ^ 2 * literalH = literalH / 16 := by ring
  rw [hq, hsq] at hfloor
  exact hfloor

/-- Conditional native existence: the strict literal scalar margin gives a nonzero
normalizable zero-energy vector. The margin itself is not proved here. -/
theorem quarter_margin_nonzero_kernel
    (hmargin : 66 * (literalA + literalH / 16) < 25 * literalMass) :
    ∃ k : (H₀).domain, H₀ k = 0 ∧ (k : P₀) ≠ 0 := by
  obtain ⟨k, hk, hfloor⟩ := quarter_weighted_kernel
  refine ⟨k, hk, ?_⟩
  have hq : ‖normalizedWeightedOutput quarter_pos‖ ^ 2 / 16 < 25 / 66 :=
    fixed52_quarter_energy_iff.mpr hmargin
  have hq0 : 0 ≤ ‖normalizedWeightedOutput quarter_pos‖ ^ 2 / 16 := by positivity
  have hc := regulatedHardyConstant_lt_rational
  have hprod : regulatedHardyConstant * (‖normalizedWeightedOutput quarter_pos‖ ^ 2 / 16) < 1 := by
    calc regulatedHardyConstant * (‖normalizedWeightedOutput quarter_pos‖ ^ 2 / 16)
        ≤ (66 / 25) * (‖normalizedWeightedOutput quarter_pos‖ ^ 2 / 16) :=
          mul_le_mul_of_nonneg_right hc.le hq0
      _ < (66 / 25) * (25 / 66) := by
          exact mul_lt_mul_of_pos_left hq (by norm_num)
      _ = 1 := by norm_num
  intro h0
  rw [h0, norm_zero] at hfloor
  nlinarith

#print axioms normalized_native_input_unit
#print axioms normalized_native_input_haar_fixed
#print axioms quarter_weighted_kernel
#print axioms quarter_literal_kernel
#print axioms quarter_margin_nonzero_kernel

end
end FCP.BFSSFixed52CombinedEndpoint
