import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD41RegulatedCutoffCorrection
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG1APairedThetaProbe

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD41Independent
noncomputable section
open MeasureTheory
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyX0OriginalXiNormAndCutoff
open FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD37 FCP.BFSSP3AuxHardyG18HBD38
open FCP.BFSSP3AuxHardyG18HBD39 FCP.BFSSP3AuxHardyG18HBD40 FCP.BFSSP3AuxHardyG18HBD41
open scoped BigOperators

private def literalCorrection (ε : ℝ) (f : SmoothCore 2) (x : Boson 2) : Fermion 2 :=
  ((2 : ℂ) * Complex.I * (regulatedHardyWeight ε x : ℂ) ^ 2) •
    (∑ a : SpinIndex, originalHardyXi pairedAlgebraData a x
      (originalFourPlaneTauCore pairedAlgebraData a f x))

private theorem literalCorrection_eq (ε : ℝ) (f : SmoothCore 2) (x : Boson 2) :
    literalCorrection ε f x =
      originalRegulatedCutoffCorrectionValue pairedAlgebraData ε f x := by
  simp only [literalCorrection, originalRegulatedCutoffCorrectionValue]

theorem original_paired_regulated_cutoff_correction_integral {ε : ℝ} (hε : 0 < ε)
    (f : SmoothCore 2) :
    (∫ x : Boson 2, inner ℂ (f x) (literalCorrection ε f x)) =
      (2 : ℂ) * (Complex.I * (∑ a : SpinIndex, inner ℂ
        (coreToL2 (originalRegulatedWeightedXi pairedAlgebraData hε a f))
        (coreToL2 (originalRegulatedWeightedTau pairedAlgebraData hε a f)))) := by
  simpa only [literalCorrection_eq] using
    (originalRegulatedCutoffCorrection_integral pairedAlgebraData hε f)

theorem original_paired_regulated_cutoff_correction_abs_re_le {ε : ℝ} (hε : 0 < ε)
    (f : SmoothCore 2)
    (hiso : (∫ x : Boson 2, regulatedHardyWeight ε x ^ 2 *
      (∑ B : ColorIndex 2, (x (8, B)) ^ 2) * ‖f x‖ ^ 2) =
      (∫ x : Boson 2, regulatedHardyWeight ε x ^ 2 * ‖x‖ ^ 2 * ‖f x‖ ^ 2) / 9) :
    |(∫ x : Boson 2, inner ℂ (f x) (literalCorrection ε f x)).re| ≤
      2 * Real.sqrt (8 / 28 : ℝ) * ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 := by
  have hmoment : OriginalRegulatedNinthAxisMoment ε f := by
    simpa only [OriginalRegulatedNinthAxisMoment] using hiso
  simpa only [literalCorrection_eq] using
    (originalRegulatedCutoffCorrection_integral_abs_re_le pairedAlgebraData hε f hmoment)

#print axioms original_paired_regulated_cutoff_correction_integral
#print axioms original_paired_regulated_cutoff_correction_abs_re_le
end
end FCP.BFSSP3AuxHardyG18HBD41Independent
