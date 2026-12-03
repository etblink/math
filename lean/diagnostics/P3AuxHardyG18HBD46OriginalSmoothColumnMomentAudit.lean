import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD46SmoothColumnTurns
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD43RegulatedMomentFromTurns

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD46Independent
noncomputable section
open MeasureTheory OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18C FCP.BFSSP3AuxHardyG18HBD36
open FCP.BFSSP3AuxHardyG18HBD43 FCP.BFSSP3AuxHardyG18HBD46

theorem original_paired_smooth_column_ninth_moment {ε : ℝ} (hε : 0 < ε)
    (η : SpinIndex → SmoothCore 2) (hc : PairedSmoothColumnIntertwines η)
    (v : SpinIndex → ℂ) :
    (∫ X : Boson 2, regulatedHardyWeight ε X ^ 2 * axisSquare 8 X *
      ‖momentColumn (fun j Y => η j Y) v X‖ ^ 2) =
      (∫ X : Boson 2, regulatedHardyWeight ε X ^ 2 * ‖X‖ ^ 2 *
        ‖momentColumn (fun j Y => η j Y) v X‖ ^ 2) / 9 :=
  originalRegulatedNinthMoment_of_turns pairedAlgebraData hε η v
    (pairedSmoothColumn_half_turn η hc) (pairedSmoothColumn_quarter_turn η hc)

#print axioms original_paired_smooth_column_ninth_moment
end
end FCP.BFSSP3AuxHardyG18HBD46Independent
