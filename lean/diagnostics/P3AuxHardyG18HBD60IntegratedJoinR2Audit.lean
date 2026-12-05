import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD60IntegratedJoinR2

/-! Independent literal paired SU(2) specialization of the integrated identity. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD60IntegratedJoinR2Independent
noncomputable section
open MeasureTheory OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyG18HBD37 FCP.BFSSP3AuxHardyG18HBD38 FCP.BFSSP3AuxHardyG18HBD41
open FCP.BFSSP3AuxHardyG18HBD60IntegratedJoinR2

theorem original_paired_integrated_diagonal_re {ε : ℝ} (hε : 0 < ε)
    (f : SmoothCore 2)
    (hJ : ∀ x : Boson 2,
      originalFourPlaneGeneratorValue pairedAlgebraData f x = (2 : ℂ) • f x) :
    (∫ x : Boson 2, inner ℂ (f x)
      (originalRegulatedAnticommutatorValue pairedAlgebraData ε f x)).re =
      2 * ‖originalReciprocalFullL2CLM hε (OAI.BFSSQuantum.AlgebraData.coreToL2 f)‖ ^ 2 +
        (∫ x : Boson 2, inner ℂ (f x)
          (originalRegulatedCutoffCorrectionValue pairedAlgebraData ε f x)).re :=
  originalRegulatedEigenTwo_diagonal_re pairedAlgebraData hε f hJ

#print axioms original_paired_integrated_diagonal_re
end
end FCP.BFSSP3AuxHardyG18HBD60IntegratedJoinR2Independent
