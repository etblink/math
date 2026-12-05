import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD60R2RegulatedEigenTwoDiagonal

/-! Check the diagonal equality and cutoff sign on the original paired data. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD60R2Independent
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyG18HBD37 FCP.BFSSP3AuxHardyG18HBD38 FCP.BFSSP3AuxHardyG18HBD41
open FCP.BFSSP3AuxHardyG18HBD60R2
open scoped BigOperators

/-- Removing the literal cutoff from the original mixed Hilbert pairing gives twice the mass. -/
theorem original_paired_diagonal_cutoff_sub_eq {ε : ℝ} (hε : 0 < ε)
    (f : SmoothCore 2)
    (hJ : ∀ x : Boson 2,
      originalFourPlaneGeneratorValue pairedAlgebraData f x = (2 : ℂ) • f x) :
    (2 * ∑ a : SpinIndex,
      (inner ℂ (coreToL2 (pairedAlgebraData.charge a f))
        (coreToL2 (originalRegulatedWeightedTau pairedAlgebraData hε a f))).re) -
      (∫ x : Boson 2,
        inner ℂ (f x) (originalRegulatedCutoffCorrectionValue pairedAlgebraData ε f x)).re =
      2 * ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 := by
  rw [← originalRegulatedWeightedAnticommutator_diagonal_re pairedAlgebraData hε f]
  exact sub_eq_iff_eq_add.mpr
    (originalRegulatedEigenTwo_diagonal_re pairedAlgebraData hε f hJ)

#print axioms original_paired_diagonal_cutoff_sub_eq
end
end FCP.BFSSP3AuxHardyG18HBD60R2Independent
