import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD37RegulatedAnticommutator
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSCSQF1OriginalNativeChargeForm

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD37Independent
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG5OriginalPotentialTauCAR FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic
open FCP.BFSSP3AuxHardyX0OriginalXiNormAndCutoff FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD37
open scoped BigOperators

theorem original_paired_regulated_anticommutator {ε : ℝ} (hε : 0 < ε)
    (f : SmoothCore 2) (x : Boson 2) :
    (∑ a : SpinIndex,
      (pairedAlgebraData.charge a
          (realCutoff (regulatedHardyWeight ε) (regulatedHardyWeight_contDiff hε)
            (originalFourPlaneTauCore pairedAlgebraData a f)) x +
        (regulatedHardyWeight ε x : ℂ) •
          originalFourPlaneTauCore pairedAlgebraData a (pairedAlgebraData.charge a f) x)) =
      (regulatedHardyWeight ε x : ℂ) • originalFourPlaneGeneratorValue pairedAlgebraData f x +
        ((2 : ℂ) * Complex.I * (regulatedHardyWeight ε x : ℂ) ^ 2) •
          (∑ a : SpinIndex, originalHardyXi pairedAlgebraData a x
            ((∑ t : Fin 4, originalHardyTau pairedAlgebraData (planeLeft t) (planeRight t) a x) (f x))) := by
  simpa only [originalFourPlaneTauCore_apply] using
    (originalRegulatedFourPlaneAnticommutator pairedAlgebraData hε f x)

#print axioms original_paired_regulated_anticommutator
end
end FCP.BFSSP3AuxHardyG18HBD37Independent
