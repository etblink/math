import ProjectionTrial
import SharpHardy

/-! Uncompiled optional consumer. This uses the previous local column bound,
without any new refinement of that bound or limiting argument. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.Fixed52ProjectionSharp
noncomputable section

open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSSU2PhysicalDomainL6H5E8AY FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSFixed52NativeEnergy FCP.BFSSFixed52WeightedTrial

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData
local notation "T₀" => originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData
local notation "ψ" => ((normalizedNativeInput : (T₀).domain) : P₀)

theorem sharp_projection :
    ∃ k : (H₀).domain, H₀ k = 0 ∧
      ψ - (k : P₀) ∈ (H₀).toFun.range.topologicalClosure ∧
      (2773 / 20000 : ℝ) < ‖(k : P₀)‖ ^ 2 := by
  have hε : (0 : ℝ) < 1 / 64 := by norm_num
  obtain ⟨k, hk, hr, hfloor⟩ := FCP.Fixed52ProjectionTrial.fixed52_projection_at hε
    (23 / 10) (by norm_num) (FCP.AngularEndpoint.aggregate FCP.SharpHardy.column_bound)
  refine ⟨k, hk, hr, ?_⟩
  apply lt_of_lt_of_le ?_ hfloor
  rw [FCP.Fixed52ProjectionRatios.normalized_energy_eq hε]
  exact FCP.Fixed52ProjectionRatios.sharp_floor

#print axioms sharp_projection
end
end FCP.Fixed52ProjectionSharp
