import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD60R3RegulatedEigenTwoPointwise

/-! Recover the doubled pointwise mass by removing the literal cutoff on the paired source. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD60R3Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD37
open FCP.BFSSP3AuxHardyG18HBD38 FCP.BFSSP3AuxHardyG18HBD41
open FCP.BFSSP3AuxHardyG18HBD60R3

/-- The signed cutoff subtraction on the original paired fiber. -/
theorem original_paired_pointwise_cutoff_sub_eq (ε : ℝ) (f : SmoothCore 2) (x : Boson 2)
    (hJ : originalFourPlaneGeneratorValue pairedAlgebraData f x = (2 : ℂ) • f x) :
    inner ℂ (f x) (originalRegulatedAnticommutatorValue pairedAlgebraData ε f x) -
      inner ℂ (f x) (originalRegulatedCutoffCorrectionValue pairedAlgebraData ε f x) =
        ((2 * (regulatedHardyWeight ε x * ‖f x‖ ^ 2) : ℝ) : ℂ) :=
  sub_eq_iff_eq_add.mpr (originalRegulatedEigenTwo_pointwise pairedAlgebraData ε f x hJ)

#print axioms original_paired_pointwise_cutoff_sub_eq
end
end FCP.BFSSP3AuxHardyG18HBD60R3Independent
