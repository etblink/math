import ProjectionAdapter
import ProjectionRatios

/-! Uncompiled candidate. This quarter-regulator endpoint uses only the existing
Fixed52End closure (plus the three additive projection modules). -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.Fixed52ProjectionTrial
noncomputable section

open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8AY FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSRD1A FCP.BFSSP3AuxRADC2BOriginalReciprocalHilbertOutputLift
open FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD35
open FCP.BFSSFixed52CombinedEndpoint FCP.BFSSFixed52NativeEnergy
open FCP.BFSSFixed52WeightedTrial FCP.Fixed52ProjectionRatios

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData
local notation "T₀" => originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData
local notation "X₀" => originalHamiltonianChargeInput pairedAlgebraData pairedGaugeData
local notation "ψ" => ((normalizedNativeInput : (T₀).domain) : P₀)

theorem fixed52_projection_at {ε : ℝ} (hε : 0 < ε) (K : ℝ) (hK : 0 ≤ K)
    (hHardy : ∀ u : (H₀).domain,
      pairedRotationHaarProjection ((u : P₀) : FullL2 2) = ((u : P₀) : FullL2 2) →
      ‖originalReciprocalHilbertOutputCLM hε (T₀ (X₀ u))‖ ^ 2 ≤
        16 * K * ‖H₀ u‖ ^ 2) :
    ∃ k : (H₀).domain, H₀ k = 0 ∧
      ψ - (k : P₀) ∈ (H₀).toFun.range.topologicalClosure ∧
      1 - K * (‖normalizedWeightedOutput hε‖ ^ 2 / 16) ≤ ‖(k : P₀)‖ ^ 2 :=
  FCP.Fixed52ProjectionAdapter.paired_projection_of_aggregate hε
    normalizedNativeInput normalized_native_input_unit (normalizedWeightedOutput hε)
    (normalized_weighted_graph hε) normalized_native_input_haar_fixed K hK hHardy

private theorem weaken_floor (K q p b : ℝ) (hK : K ≤ 66 / 25) (hq : 0 ≤ q)
    (hf : b < 1 - (66 / 25) * q) (hp : 1 - K * q ≤ p) : b < p := by
  linarith [mul_le_mul_of_nonneg_right hK hq]

theorem quarter_projection :
    ∃ k : (H₀).domain, H₀ k = 0 ∧
      ψ - (k : P₀) ∈ (H₀).toFun.range.topologicalClosure ∧
      (1 / 225 : ℝ) < ‖(k : P₀)‖ ^ 2 := by
  obtain ⟨k, hk, hr, hfloor⟩ := fixed52_projection_at quarter_pos
    regulatedHardyConstant regulatedHardyConstant_nonneg
    (FCP.BFSSP3AuxHardyG18HBD68EIndependent.original_fixed_aggregate_regulatedHardy quarter_pos)
  refine ⟨k, hk, hr, ?_⟩
  refine weaken_floor regulatedHardyConstant (‖normalizedWeightedOutput quarter_pos‖ ^ 2 / 16)
    (‖(k : P₀)‖ ^ 2) (1 / 225) regulatedHardyConstant_lt_rational.le (by positivity) ?_ hfloor
  rw [normalized_energy_eq quarter_pos]
  exact quarter_floor

#print axioms fixed52_projection_at
#print axioms quarter_projection

end
end FCP.Fixed52ProjectionTrial
