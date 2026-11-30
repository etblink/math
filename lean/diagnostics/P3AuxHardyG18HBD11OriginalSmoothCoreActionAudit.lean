import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD11PairedSmoothCoreAction

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD11Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD3
open FCP.BFSSP3AuxHardyG18HBD8 FCP.BFSSP3AuxHardyG18HBD11
open scoped BigOperators

theorem original_paired_core_plane_evaluation (i : SpaceIndex) (t : ℝ) (f : SmoothCore 2)
    (X : Boson 2) :
    pairedPlaneCoreAction i t f X =
      planeFiber pairedAlgebraData i t (f (orbitalPlaneIsometry i t X)) ∧
      (pairedPlaneCoreAction i t).symm f X =
        (planeFiber pairedAlgebraData i t).symm (f ((orbitalPlaneIsometry i t).symm X)) :=
  ⟨pairedPlaneCoreAction_apply i t f X, pairedPlaneCoreAction_symm_apply i t f X⟩

theorem original_paired_core_fermion_rotation (i : SpaceIndex) (t : ℝ)
    (b : SpinIndex) (B : ColorIndex 2) (f : SmoothCore 2) :
    pairedPlaneCoreAction i t (pairedAlgebraData.fermionAction b B f) =
      ∑ a : SpinIndex, NormedSpace.exp (spinPlaneCoefficient pairedAlgebraData i t) a b •
        pairedAlgebraData.fermionAction a B (pairedPlaneCoreAction i t f) :=
  pairedPlaneCoreAction_fermionAction i t b B f

#print axioms original_paired_core_plane_evaluation
#print axioms original_paired_core_fermion_rotation
end
end FCP.BFSSP3AuxHardyG18HBD11Independent
