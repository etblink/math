import ProjectedEndpoint
import diagnostics.BFSSFixed52CombinedEndpoint

/-! LOCAL CANDIDATE, not qualified. **The new criterion for the existing literal FIXED52 trial.**

`47 literalA < 20 literalMass` gives a nonzero kernel vector of the original Hamiltonian; the earlier statement (`BFSSFixed52AuxMarginEndpoint`) needs `66 literalA < 25 literalMass`.
The inequality itself (O5) is a hypothesis here: **not proved, not evaluated.** This file depends on archived modules; the five files before it do not use this trial. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.ProjectedFixed52
noncomputable section
open OAI.BFSSQuantum FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.BFSSSU2PhysicalDomainL6H5E8BE FCP.BFSSFixed52WeightedIntegral

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData

/-- **Existence from the strict literal inequality with the new constant.** -/
theorem kernel_of_literal_margin (h : 47 * literalA < 20 * literalMass) : ∃ k : (H₀).domain, H₀ k = 0 ∧ (k : P₀) ≠ 0 :=
  ProjectedEndpoint.kernel_of_weighted_ratio FCP.BFSSFixed52NativeEnergy.normalizedNativeInput FCP.BFSSFixed52CombinedEndpoint.normalized_native_input_unit FCP.BFSSFixed52CombinedEndpoint.normalized_native_input_haar_fixed literalMass_pos
    (fun _ hε => ⟨FCP.BFSSFixed52WeightedTrial.normalizedWeightedOutput hε, FCP.BFSSFixed52WeightedTrial.normalized_weighted_graph hε, normalized_weighted_energy_integral hε⟩) h

/-- The new condition is weaker than the earlier one when `literalMass > 0`. -/
theorem weaker (h : 66 * literalA < 25 * literalMass) : 47 * literalA < 20 * literalMass := by
  have := literalMass_pos
  linarith

#print axioms kernel_of_literal_margin
#print axioms weaker
end
end FCP.ProjectedFixed52
