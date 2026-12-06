import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD68BReciprocalMassCompression
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD67AFourPlaneHighestSpinor

/-! Read the scalar compression on the exact highest-spinor combination. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD68BIndependent
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyG18HBD46 FCP.BFSSP3AuxHardyG18HBD67A FCP.BFSSP3AuxHardyG18HBD68B
open scoped BigOperators

theorem original_highest_spinor_reciprocal_mass_sq {ε : ℝ} (hε : 0 < ε)
    (η : SpinIndex → SmoothCore 2) (hc : PairedSmoothColumnIntertwines η) (a : SpinIndex) :
    ‖originalReciprocalFullL2CLM hε (coreToL2
      (∑ b : SpinIndex, fourPlaneHighestSpinor b • η b))‖ ^ 2 =
      (∑ b : SpinIndex, ‖fourPlaneHighestSpinor b‖ ^ 2) *
        ‖originalReciprocalFullL2CLM hε (coreToL2 (η a))‖ ^ 2 :=
  pairedReciprocal_column_norm_sq hε η hc fourPlaneHighestSpinor a

#print axioms original_highest_spinor_reciprocal_mass_sq
end
end FCP.BFSSP3AuxHardyG18HBD68BIndependent
