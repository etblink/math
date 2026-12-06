import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD68AHighestSpinorHardy

/-! Read back the regulated estimate on the actual invariant-core linear combination. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD68AIndependent
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyG18HBD35 FCP.BFSSP3AuxHardyG18HBD46
open FCP.BFSSP3AuxHardyG18HBD67A FCP.BFSSP3AuxHardyG18HBD68A
open scoped BigOperators

attribute [local irreducible] pairedAlgebraData pairedGaugeData fourPlaneHighestSpinor

theorem original_invariant_highest_spinor_regulatedHardy {ε : ℝ} (hε : 0 < ε)
    (φ : SpinIndex → pairedGaugeData.invariantCore)
    (hc : PairedSmoothColumnIntertwines (fun a => (φ a).val)) :
    let f : pairedGaugeData.invariantCore := ∑ a : SpinIndex, fourPlaneHighestSpinor a • φ a
    ‖originalReciprocalFullL2CLM hε (coreToL2 f.val)‖ ^ 2 ≤
      regulatedHardyConstant * pairedAlgebraData.coreForm f.val := by
  intro f
  have hsum : f.val = ∑ a : SpinIndex, fourPlaneHighestSpinor a • (φ a).val := by
    change pairedGaugeData.invariantCore.subtype (∑ a : SpinIndex, fourPlaneHighestSpinor a • φ a) = _
    simp only [map_sum, map_smul, Submodule.subtype_apply]
  rw [hsum]
  exact pairedHighestSpinor_regulatedHardy hε (fun a => (φ a).val) hc

#print axioms original_invariant_highest_spinor_regulatedHardy
end
end FCP.BFSSP3AuxHardyG18HBD68AIndependent
