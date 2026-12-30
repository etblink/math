import SharpHardy
import diagnostics.BFSSFixed52CombinedEndpoint

/-! The new constant in the endpoint, and in the criterion for the existing literal FIXED52 trial.

`kernel_of_ratio` needs `23 A < 10 M`; for the literal 52-row trial this reads
`23 literalA < 10 literalMass`. **Both inequalities are hypotheses here**: not proved, not
evaluated. The input data of the literal trial are the archived ones used in `ProjectedFixed52`. -/

set_option maxRecDepth 4096

namespace FCP.SharpFixed52
noncomputable section
open OAI.BFSSQuantum FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSFixed52WeightedIntegral

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData

/-- **Existence from `23 literalA < 10 literalMass`** (hypothesis `h` open). -/
theorem kernel_of_literal_margin (h : 23 * literalA < 10 * literalMass) :
    ∃ k : (H₀).domain, H₀ k = 0 ∧ (k : P₀) ≠ 0 :=
  AngularEndpoint.kernel_of_ratio SharpHardy.column_bound (by norm_num)
    FCP.BFSSFixed52NativeEnergy.normalizedNativeInput
    FCP.BFSSFixed52CombinedEndpoint.normalized_native_input_unit
    FCP.BFSSFixed52CombinedEndpoint.normalized_native_input_haar_fixed literalMass_pos
    (fun _ hε => ⟨FCP.BFSSFixed52WeightedTrial.normalizedWeightedOutput hε,
      FCP.BFSSFixed52WeightedTrial.normalized_weighted_graph hε, normalized_weighted_energy_integral hε⟩)
    (by linarith)

/-- The new condition is weaker than `47 literalA < 20 literalMass`. -/
theorem weaker (h : 47 * literalA < 20 * literalMass) : 23 * literalA < 10 * literalMass := by
  have := literalMass_pos
  linarith

#print axioms kernel_of_literal_margin
#print axioms weaker
end
end FCP.SharpFixed52
