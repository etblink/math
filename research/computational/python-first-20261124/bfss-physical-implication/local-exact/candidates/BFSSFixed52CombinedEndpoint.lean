import diagnostics.Fixed52ExchangeChunks.WeightedIntegral
import diagnostics.BFSSFixed52HaarAudit
import diagnostics.P3AuxHardyG18HBD68EWeightedRangeEndpointAudit

/-! PROOF CANDIDATE (FIXED52-BU): source-reviewed against the donor statements on main
at 88231fb0a6973a243c7171701c094137272e0570, not elaborated or kernel replayed locally.

Combine the qualified BT, AL and G18HBD68E consumers on the same literal normalized
trial. The only premise left open is the strict literal scalar margin.
The `open` list repeats the one used by the qualified G18HBD68E independent audit;
FIXED52 constants are fully qualified to avoid ambiguity. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52CombinedEndpoint
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8AY FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSP3AuxRADC3OriginalPhysicalWeightedChargeGraph
open FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD35

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData
local notation "T₀" => originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData

theorem quarter_pos : (0 : ℝ) < 1 / 4 := by norm_num

/-- The BQ native input has unit norm in the physical space. -/
theorem normalized_native_input_unit :
    ‖((FCP.BFSSFixed52NativeEnergy.normalizedNativeInput : (T₀).domain) : P₀)‖ = 1 := by
  show ‖FCP.BFSSFixed52DomainAdapter.normalizedPhysicalTrial‖ = 1
  first
    | exact FCP.BFSSFixed52WeakPairing.normalized_fixed52_native_unit.2
    | (rw [← Submodule.coe_norm]; exact FCP.BFSSFixed52WeakPairing.normalized_fixed52_native_unit.2)
    | simpa using FCP.BFSSFixed52WeakPairing.normalized_fixed52_native_unit.2

/-- AL fixedness, read on the same physical vector that BQ and BS use. -/
theorem normalized_native_input_haar_fixed :
    pairedRotationHaarProjection
        (((FCP.BFSSFixed52NativeEnergy.normalizedNativeInput : (T₀).domain) : P₀) : FullL2 2) =
      (((FCP.BFSSFixed52NativeEnergy.normalizedNativeInput : (T₀).domain) : P₀) : FullL2 2) := by
  show pairedRotationHaarProjection FCP.BFSSFixed52Independent.normalizedFixed52HilbertTrial =
    FCP.BFSSFixed52Independent.normalizedFixed52HilbertTrial
  exact FCP.BFSSFixed52Independent.normalized_fixed52_haar_fixed

/-- G18HBD68E applied to the literal trial and BS weighted output at regulator 1/4. -/
theorem quarter_weighted_kernel :
    ∃ k : (H₀).domain, H₀ k = 0 ∧
      1 - regulatedHardyConstant *
          (‖FCP.BFSSFixed52WeightedTrial.normalizedWeightedOutput quarter_pos‖ ^ 2 / 16) ≤
        ‖(k : P₀)‖ ^ 2 :=
  FCP.BFSSP3AuxHardyG18HBD68EIndependent.original_kernel_of_fixed_weighted_trial quarter_pos
    FCP.BFSSFixed52NativeEnergy.normalizedNativeInput normalized_native_input_unit
    (FCP.BFSSFixed52WeightedTrial.normalizedWeightedOutput quarter_pos)
    (FCP.BFSSFixed52WeightedTrial.normalized_weighted_graph quarter_pos)
    normalized_native_input_haar_fixed

/-- With BT's literal integrals, the kernel floor is the literal quotient. -/
theorem quarter_literal_kernel :
    ∃ k : (H₀).domain, H₀ k = 0 ∧
      1 - regulatedHardyConstant *
          ((FCP.BFSSFixed52WeightedIntegral.literalA +
              FCP.BFSSFixed52WeightedIntegral.literalH / 16) /
            FCP.BFSSFixed52WeightedIntegral.literalMass) ≤
        ‖(k : P₀)‖ ^ 2 := by
  obtain ⟨k, hk, hfloor⟩ := quarter_weighted_kernel
  refine ⟨k, hk, ?_⟩
  have hq := FCP.BFSSFixed52WeightedIntegral.normalized_weighted_energy_integral quarter_pos
  have hsq : ((1 : ℝ) / 4) ^ 2 * FCP.BFSSFixed52WeightedIntegral.literalH =
      FCP.BFSSFixed52WeightedIntegral.literalH / 16 := by ring
  rw [hq, hsq] at hfloor
  exact hfloor

/-- Conditional native existence: the strict literal scalar margin gives a nonzero
normalizable zero-energy vector. The margin itself is not proved here. -/
theorem quarter_margin_nonzero_kernel
    (hmargin : 66 * (FCP.BFSSFixed52WeightedIntegral.literalA +
        FCP.BFSSFixed52WeightedIntegral.literalH / 16) <
      25 * FCP.BFSSFixed52WeightedIntegral.literalMass) :
    ∃ k : (H₀).domain, H₀ k = 0 ∧ (k : P₀) ≠ 0 := by
  obtain ⟨k, hk, hfloor⟩ := quarter_weighted_kernel
  refine ⟨k, hk, ?_⟩
  set q := ‖FCP.BFSSFixed52WeightedTrial.normalizedWeightedOutput quarter_pos‖ ^ 2 / 16 with hqdef
  have hq : q < 25 / 66 := by
    rw [hqdef]
    exact FCP.BFSSFixed52WeightedIntegral.fixed52_quarter_energy_iff.mpr hmargin
  have hq0 : 0 ≤ q := by rw [hqdef]; positivity
  have hc := regulatedHardyConstant_lt_rational
  have hprod : regulatedHardyConstant * q < 1 := by
    calc regulatedHardyConstant * q ≤ (66 / 25) * q := mul_le_mul_of_nonneg_right hc.le hq0
      _ < (66 / 25) * (25 / 66) := mul_lt_mul_of_pos_left hq (by norm_num)
      _ = 1 := by norm_num
  intro h0
  rw [h0, norm_zero, zero_pow (by norm_num)] at hfloor
  linarith

#print axioms normalized_native_input_unit
#print axioms normalized_native_input_haar_fixed
#print axioms quarter_weighted_kernel
#print axioms quarter_literal_kernel
#print axioms quarter_margin_nonzero_kernel

end
end FCP.BFSSFixed52CombinedEndpoint
