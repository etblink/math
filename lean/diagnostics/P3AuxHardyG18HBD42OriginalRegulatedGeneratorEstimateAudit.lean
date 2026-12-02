import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD42RegulatedGeneratorEstimate
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG1APairedThetaProbe

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD42Independent
noncomputable section
open MeasureTheory
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD37 FCP.BFSSP3AuxHardyG18HBD39
open FCP.BFSSP3AuxHardyG18HBD42
open scoped BigOperators

private def literalWeightedGenerator (ε : ℝ) (f : SmoothCore 2) (x : Boson 2) : Fermion 2 :=
  (regulatedHardyWeight ε x : ℂ) • originalFourPlaneGeneratorValue pairedAlgebraData f x

private theorem literalWeightedGenerator_eq (ε : ℝ) (f : SmoothCore 2) (x : Boson 2) :
    literalWeightedGenerator ε f x =
      originalRegulatedGeneratorValue pairedAlgebraData ε f x := by
  simp only [literalWeightedGenerator, originalRegulatedGeneratorValue]

theorem original_paired_regulated_generator_integral_re_le {ε : ℝ} (hε : 0 < ε)
    (f : SmoothCore 2)
    (hiso : (∫ x : Boson 2, regulatedHardyWeight ε x ^ 2 *
      (∑ B : ColorIndex 2, (x (8, B)) ^ 2) * ‖f x‖ ^ 2) =
      (∫ x : Boson 2, regulatedHardyWeight ε x ^ 2 * ‖x‖ ^ 2 * ‖f x‖ ^ 2) / 9) :
    (∫ x : Boson 2, inner ℂ (f x) (literalWeightedGenerator ε f x)).re ≤
      8 * Real.sqrt (pairedAlgebraData.coreForm f *
        ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 / 28) +
      2 * Real.sqrt (8 / 28 : ℝ) * ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 := by
  have hmoment : OriginalRegulatedNinthAxisMoment ε f := by
    simpa only [OriginalRegulatedNinthAxisMoment] using hiso
  simpa only [literalWeightedGenerator_eq] using
    (originalRegulatedGenerator_integral_re_le pairedAlgebraData hε f hmoment)

#print axioms original_paired_regulated_generator_integral_re_le
end
end FCP.BFSSP3AuxHardyG18HBD42Independent
