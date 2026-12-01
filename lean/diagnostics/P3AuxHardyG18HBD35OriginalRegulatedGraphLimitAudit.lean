import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD35RegulatedGraphLimit

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD35Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSNAG0 FCP.BFSSCSQF1 FCP.BFSSRD1A FCP.BFSSRD1B
open FCP.BFSSSU2PhysicalDomainL6H5E8AY FCP.BFSSSU2PhysicalDomainL6H5E8BE
open FCP.BFSSP3AuxRADC2BOriginalReciprocalHilbertOutputLift
open FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD33
open FCP.BFSSP3AuxHardyG18HBD34 FCP.BFSSP3AuxHardyG18HBD35
open scoped BigOperators Matrix.Norms.L2Operator

local notation "P₀" => pairedGaugeData.physicalSpace
local notation "T₀" => originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData
local notation "Q₀" => individualPhysicalOperator pairedAlgebraData pairedGaugeData
local notation "X₀" => originalHamiltonianChargeInput pairedAlgebraData pairedGaugeData

/-- The same original Hamiltonian input has spinor covariance and the regulated
aggregate bound, given its simultaneous core approximations for each charge. -/
theorem original_fixed_second_charge_hardy_of_core_limits {ε : ℝ} (hε : 0 < ε)
    (u : (H₀).domain)
    (hu : pairedRotationHaarProjection ((u : P₀) : FullL2 2) = ((u : P₀) : FullL2 2))
    (happrox : ∀ a : SpinIndex,
      ((Q₀ a (pairedIndividualInput a (X₀ u)) : FullL2 2), (H₀ u : FullL2 2)) ∈
        closure (pairedRegulatedCorePairs hε a)) :
    (∀ (g : PairedRotationGroup) (a : SpinIndex),
      pairedRotationAction g (Q₀ a (pairedIndividualInput a (X₀ u)) : FullL2 2) =
        ∑ b : SpinIndex, (↑(pairedRotationSpinMatrix (g : RotationAmbient) b a) : ℂ) •
          (Q₀ b (pairedIndividualInput b (X₀ u)) : FullL2 2)) ∧
      ‖originalReciprocalHilbertOutputCLM hε (T₀ (X₀ u))‖ ^ 2 ≤
        16 * regulatedHardyConstant * ‖H₀ u‖ ^ 2 := by
  refine ⟨fun g a => pairedFixedHamiltonianChargeIntertwines u hu g a, ?_⟩
  exact paired_aggregate_hardy hε regulatedHardyConstant u
    (fun a w hw => pairedSecondChargeHardy_of_core_limits hε u a (happrox a) w hw)

#print axioms original_fixed_second_charge_hardy_of_core_limits
end
end FCP.BFSSP3AuxHardyG18HBD35Independent
