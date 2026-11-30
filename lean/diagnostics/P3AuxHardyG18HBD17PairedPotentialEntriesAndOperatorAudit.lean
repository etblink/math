import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD17PotentialEntriesAndOperator

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD17Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD11
open FCP.BFSSP3AuxHardyG18HBD17
open scoped BigOperators Matrix.Norms.Operator

set_option maxRecDepth 4096 in
theorem original_paired_potential_entry (i : SpaceIndex) (hi : i ≠ 8)
    (t : ℝ) (p q : SpaceIndex) (α β : SpinIndex) :
    (∑ ν : SpinIndex, (↑(realSpinPlaneRotation pairedAlgebraData i t ν α) : ℂ) *
      (↑(pairedAlgebraData.gammaTwo p q ν β) : ℂ)) =
      ∑ k : SpaceIndex, ∑ l : SpaceIndex, ∑ b : SpinIndex,
        ((↑(realSpatialPlaneRotation i t p k) : ℂ) *
          (↑(realSpatialPlaneRotation i t q l) : ℂ)) *
        ((↑(pairedAlgebraData.gammaTwo k l α b) : ℂ) * (↑(realSpinPlaneRotation pairedAlgebraData i t β b) : ℂ)) :=
  potential_gammaTwo_entry pairedAlgebraData i hi t p q α β

set_option maxRecDepth 4096 in
theorem original_paired_potential_operator (i : SpaceIndex) (t : ℝ)
    (b : SpinIndex) (k l : SpaceIndex) (A B C : ColorIndex 2) (f : SmoothCore 2) :
    pairedPlaneCoreAction i t
        (pairedAlgebraData.fermionAction b A
          (AlgebraData.position (N := 2) k B (AlgebraData.position (N := 2) l C f))) =
      ∑ a : SpinIndex, ∑ p : SpaceIndex, ∑ q : SpaceIndex,
        ((↑(realSpinPlaneRotation pairedAlgebraData i t a b) : ℂ) *
          ((↑(realSpatialPlaneRotation i t p k) : ℂ) *
            (↑(realSpatialPlaneRotation i t q l) : ℂ))) •
        pairedAlgebraData.fermionAction a A
          (AlgebraData.position (N := 2) p B
            (AlgebraData.position (N := 2) q C (pairedPlaneCoreAction i t f))) :=
  paired_potential_operator_intertwining i t b k l A B C f

#print axioms original_paired_potential_entry
#print axioms original_paired_potential_operator
end
end FCP.BFSSP3AuxHardyG18HBD17Independent
