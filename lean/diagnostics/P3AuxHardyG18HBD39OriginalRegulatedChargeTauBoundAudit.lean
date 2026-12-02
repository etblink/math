import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD39RegulatedChargeTauBound
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG1APairedThetaProbe

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD39Independent
noncomputable section
open MeasureTheory
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD38 FCP.BFSSP3AuxHardyG18HBD39
open scoped BigOperators

theorem original_paired_regulated_mixed_charge_tau_le {ε : ℝ} (hε : 0 < ε) (f : SmoothCore 2)
    (hiso : (∫ x : Boson 2, regulatedHardyWeight ε x ^ 2 *
      (∑ B : ColorIndex 2, (x (8, B)) ^ 2) * ‖f x‖ ^ 2) =
      (∫ x : Boson 2, regulatedHardyWeight ε x ^ 2 * ‖x‖ ^ 2 * ‖f x‖ ^ 2) / 9) :
    2 * (∑ a : SpinIndex, (inner ℂ (coreToL2 (pairedAlgebraData.charge a f))
      (coreToL2 (originalRegulatedWeightedTau pairedAlgebraData hε a f))).re) ≤
      8 * Real.sqrt
        (pairedAlgebraData.coreForm f * ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 / 28) :=
  originalRegulatedMixedChargeTau_le pairedAlgebraData hε f hiso

#print axioms original_paired_regulated_mixed_charge_tau_le
end
end FCP.BFSSP3AuxHardyG18HBD39Independent
