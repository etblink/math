import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD38RegulatedWeightedPairing
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG1APairedThetaProbe

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD38Independent
noncomputable section
open MeasureTheory
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG5OriginalPotentialTauCAR FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic
open FCP.BFSSP3AuxHardyX0OriginalXiNormAndCutoff FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD37
open FCP.BFSSP3AuxHardyG18HBD38
open scoped BigOperators

theorem original_paired_regulated_weighted_pairing {ε : ℝ} (hε : 0 < ε) (f : SmoothCore 2) :
    (∫ x : Boson 2, inner ℂ (f x)
      ((regulatedHardyWeight ε x : ℂ) • originalFourPlaneGeneratorValue pairedAlgebraData f x +
        ((2 : ℂ) * Complex.I * (regulatedHardyWeight ε x : ℂ) ^ 2) •
          ∑ a : SpinIndex, originalHardyXi pairedAlgebraData a x
            ((∑ t : Fin 4, originalHardyTau pairedAlgebraData (planeLeft t) (planeRight t) a x)
              (f x)))).re =
      2 * ∑ a : SpinIndex, (inner ℂ (coreToL2 (pairedAlgebraData.charge a f))
        (coreToL2 (originalRegulatedWeightedTau pairedAlgebraData hε a f))).re := by
  simpa only [originalRegulatedAnticommutatorValue, originalFourPlaneTauCore_apply] using
    (originalRegulatedWeightedAnticommutator_diagonal_re pairedAlgebraData hε f)

#print axioms original_paired_regulated_weighted_pairing
end
end FCP.BFSSP3AuxHardyG18HBD38Independent
