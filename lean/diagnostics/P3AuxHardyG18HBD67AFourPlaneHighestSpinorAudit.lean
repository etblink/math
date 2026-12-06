import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD67AFourPlaneHighestSpinor

/-! The nonzero concrete spinor and the four literal normalized spin terms. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD67AIndependent
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic FCP.BFSSP3AuxHardyG18HBD67A
open scoped BigOperators Matrix

theorem original_highest_spinor_certificate :
    fourPlaneHighestSpinor ≠ 0 ∧
      (∑ t : Fin 4, (-Complex.I) •
        ((pairedAlgebraData.sourceSpinPlaneGenerator (planeLeft t) (planeRight t)).map Complex.ofReal *ᵥ
          fourPlaneHighestSpinor)) = (2 : ℂ) • fourPlaneHighestSpinor := by
  refine ⟨?_, pairedFourPlaneHighestSpinor_weight⟩
  intro h
  have h8 := congrFun h (8 : SpinIndex)
  rw [fourPlaneHighestSpinor_coord_eight, Pi.zero_apply] at h8
  exact one_ne_zero h8

#print axioms original_highest_spinor_certificate
end
end FCP.BFSSP3AuxHardyG18HBD67AIndependent
