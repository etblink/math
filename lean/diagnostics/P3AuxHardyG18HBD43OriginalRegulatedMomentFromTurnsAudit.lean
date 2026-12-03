import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD43RegulatedMomentFromTurns
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG1APairedThetaProbe

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD43Independent
noncomputable section
open MeasureTheory OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18C FCP.BFSSP3AuxHardyG18E FCP.BFSSP3AuxHardyG18F FCP.BFSSP3AuxHardyG18G
open FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD43
open scoped BigOperators

theorem original_paired_regulated_ninth_moment_of_turns {ε : ℝ}
    (hε : 0 < ε) (η : SpinIndex → SmoothCore 2) (v : SpinIndex → ℂ)
    (hhalf : ∀ i : SpaceIndex, i ≠ 8 → ∀ (a : SpinIndex) (X : Boson 2),
      halfFiber pairedAlgebraData i (η a (halfSpatial i X)) =
        momentColumn (fun j Y => η j Y) (fun j => halfSpin pairedAlgebraData i j a) X)
    (hquarter : ∀ i : SpaceIndex, i ≠ 8 → ∀ (a : SpinIndex) (X : Boson 2),
      quarterFiber pairedAlgebraData i (η a (quarterSpatial i X)) =
        momentColumn (fun j Y => η j Y) (fun j => quarterSpin pairedAlgebraData i j a) X) :
    (∫ X : Boson 2, regulatedHardyWeight ε X ^ 2 * (∑ A : ColorIndex 2, (X (8, A)) ^ 2) *
      ‖momentColumn (fun j Y => η j Y) v X‖ ^ 2) =
      (∫ X : Boson 2, regulatedHardyWeight ε X ^ 2 * ‖X‖ ^ 2 *
        ‖momentColumn (fun j Y => η j Y) v X‖ ^ 2) / 9 := by
  simpa only [axisSquare] using
    (originalRegulatedNinthMoment_of_turns pairedAlgebraData hε η v hhalf hquarter)

#print axioms original_paired_regulated_ninth_moment_of_turns
end
end FCP.BFSSP3AuxHardyG18HBD43Independent
