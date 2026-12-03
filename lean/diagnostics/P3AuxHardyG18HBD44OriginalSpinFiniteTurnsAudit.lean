import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD44SpinFiniteTurns
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG1APairedThetaProbe

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD44Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18B FCP.BFSSP3AuxHardyG18F
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD44

theorem original_paired_spin_half_turn (i : SpaceIndex) (hi : i ≠ 8) :
    (realSpinPlaneRotation pairedAlgebraData i Real.pi).map Complex.ofReal =
      (pairedAlgebraData.gamma i * pairedAlgebraData.gamma 8).map Complex.ofReal := by
  simpa only [halfSpin] using realSpinPlaneRotation_pi_map pairedAlgebraData i hi

#print axioms original_paired_spin_half_turn

theorem original_paired_spin_quarter_turn (i : SpaceIndex) (hi : i ≠ 8) :
    (realSpinPlaneRotation pairedAlgebraData i (Real.pi / 2)).map Complex.ofReal =
      (1 / Real.sqrt 2 : ℝ) •
        ((1 : CMat) + (pairedAlgebraData.gamma i * pairedAlgebraData.gamma 8).map Complex.ofReal) := by
  simpa only [quarterSpin, ite_eq_right hi, halfSpin] using
    realSpinPlaneRotation_pi_div_two_map pairedAlgebraData i hi

#print axioms original_paired_spin_quarter_turn
end
end FCP.BFSSP3AuxHardyG18HBD44Independent
