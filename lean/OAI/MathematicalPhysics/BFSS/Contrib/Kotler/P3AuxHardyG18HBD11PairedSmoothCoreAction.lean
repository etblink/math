import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD4PairedThetaConjugation
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD9OrbitalSmoothCorePullback

/-! The original orbital and fiber plane action together on the literal smooth core. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD11
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD3
open FCP.BFSSP3AuxHardyG18HBD4 FCP.BFSSP3AuxHardyG18HBD8 FCP.BFSSP3AuxHardyG18HBD9
open scoped BigOperators

set_option maxRecDepth 4096 in
private def fiberCoreEquiv (U : Fermion 2 ≃ₗᵢ[ℂ] Fermion 2) :
    SmoothCore 2 ≃ₗ[ℂ] SmoothCore 2 := by
  refine LinearEquiv.ofLinearMap
    (TestFunction.postcompCLM U.toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap
    (TestFunction.postcompCLM U.symm.toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap
    ?_ ?_
  · apply LinearMap.ext
    intro f
    apply DFunLike.ext
    intro X
    change U (U.symm (f X)) = f X
    exact U.apply_symm_apply (f X)
  · apply LinearMap.ext
    intro f
    apply DFunLike.ext
    intro X
    change U.symm (U (f X)) = f X
    exact U.symm_apply_apply (f X)

/-- The literal action sends a test function to the original fiber unitary applied after orbital pullback. -/
def pairedPlaneCoreAction (i : SpaceIndex) (t : ℝ) :
    SmoothCore 2 ≃ₗ[ℂ] SmoothCore 2 :=
  (orbitalPlanePullback i t).trans (fiberCoreEquiv (planeFiber pairedAlgebraData i t))

set_option maxRecDepth 4096 in
theorem pairedPlaneCoreAction_apply (i : SpaceIndex) (t : ℝ) (f : SmoothCore 2)
    (X : Boson 2) :
    pairedPlaneCoreAction i t f X =
      planeFiber pairedAlgebraData i t (f (orbitalPlaneIsometry i t X)) :=
  rfl

set_option maxRecDepth 4096 in
theorem pairedPlaneCoreAction_symm_apply (i : SpaceIndex) (t : ℝ) (f : SmoothCore 2)
    (X : Boson 2) :
    (pairedPlaneCoreAction i t).symm f X =
      (planeFiber pairedAlgebraData i t).symm (f ((orbitalPlaneIsometry i t).symm X)) :=
  rfl

attribute [local irreducible] planeK

set_option maxRecDepth 4096 in
private theorem plane_theta_intertwining (i : SpaceIndex) (t : ℝ)
    (b : SpinIndex) (B : ColorIndex 2) :
    (planeUnitary pairedAlgebraData i t : Op) * pairedAlgebraData.theta b B =
      (∑ a : SpinIndex, NormedSpace.exp (spinPlaneCoefficient pairedAlgebraData i t) a b •
        pairedAlgebraData.theta a B) * (planeUnitary pairedAlgebraData i t : Op) := by
  let U := planeUnitary pairedAlgebraData i t
  let X := pairedAlgebraData.theta b B
  let Y : Op := ∑ a : SpinIndex, NormedSpace.exp (spinPlaneCoefficient pairedAlgebraData i t) a b •
    pairedAlgebraData.theta a B
  have hU : star (U : Op) * (U : Op) = 1 := Unitary.star_mul_self_of_mem U.property
  have h : (U : Op) * X * star (U : Op) = Y := paired_theta_conjugation i t b B
  change (U : Op) * X = Y * (U : Op)
  calc
    _ = ((U : Op) * X * star (U : Op)) * (U : Op) := by
      rw [mul_assoc ((U : Op) * X), hU, mul_one]
    _ = _ := congrArg (fun A : Op => A * (U : Op)) h

set_option maxRecDepth 4096 in
theorem pairedPlaneCoreAction_fermionAction (i : SpaceIndex) (t : ℝ)
    (b : SpinIndex) (B : ColorIndex 2) (f : SmoothCore 2) :
    pairedPlaneCoreAction i t (pairedAlgebraData.fermionAction b B f) =
      ∑ a : SpinIndex, NormedSpace.exp (spinPlaneCoefficient pairedAlgebraData i t) a b •
        pairedAlgebraData.fermionAction a B (pairedPlaneCoreAction i t f) := by
  apply DFunLike.ext
  intro X
  let ev : SmoothCore 2 →ₗ[ℂ] Fermion 2 :=
    { toFun := fun g => g X
      map_add' := fun g h => rfl
      map_smul' := fun c g => rfl }
  change pairedPlaneCoreAction i t (pairedAlgebraData.fermionAction b B f) X =
    ev (∑ a : SpinIndex, NormedSpace.exp (spinPlaneCoefficient pairedAlgebraData i t) a b •
      pairedAlgebraData.fermionAction a B (pairedPlaneCoreAction i t f))
  rw [map_sum]
  let U : Op := (planeUnitary pairedAlgebraData i t : Op)
  let v : Fermion 2 := f (orbitalPlaneIsometry i t X)
  change U (pairedAlgebraData.theta b B v) =
    ∑ a : SpinIndex, NormedSpace.exp (spinPlaneCoefficient pairedAlgebraData i t) a b •
      pairedAlgebraData.theta a B (U v)
  have h := congrArg (fun A : Op => A v) (plane_theta_intertwining i t b B)
  change U (pairedAlgebraData.theta b B v) =
    (∑ a : SpinIndex, NormedSpace.exp (spinPlaneCoefficient pairedAlgebraData i t) a b •
      pairedAlgebraData.theta a B) (U v) at h
  simpa only [sum_apply, smul_apply] using h

#print axioms pairedPlaneCoreAction_apply
#print axioms pairedPlaneCoreAction_symm_apply
#print axioms pairedPlaneCoreAction_fermionAction
end
end FCP.BFSSP3AuxHardyG18HBD11
