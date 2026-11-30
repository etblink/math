import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD10OrbitalCoordinateDerivative
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD11PairedSmoothCoreAction

/-! Lift the checked orbital identities to the combined plane action on the original core. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD12
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD7
open FCP.BFSSP3AuxHardyG18HBD9 FCP.BFSSP3AuxHardyG18HBD10 FCP.BFSSP3AuxHardyG18HBD11
open scoped BigOperators

private def fiberMap (i : SpaceIndex) (t : ℝ) : SmoothCore 2 →ₗ[ℂ] SmoothCore 2 :=
  (TestFunction.postcompCLM
    (planeFiber pairedAlgebraData i t).toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap

set_option maxRecDepth 4096 in
private theorem lift_orbital_column (i : SpaceIndex) (t : ℝ) (k : SpaceIndex)
    (f : SmoothCore 2) (D : SpaceIndex → (SmoothCore 2 →ₗ[ℂ] SmoothCore 2))
    (hOrbital : orbitalPlanePullback i t (D k f) =
      ∑ l : SpaceIndex, (↑(realSpatialPlaneRotation i t l k) : ℂ) •
        D l (orbitalPlanePullback i t f))
    (hFiber : ∀ l : SpaceIndex, ∀ g : SmoothCore 2,
      fiberMap i t (D l g) = D l (fiberMap i t g)) :
    pairedPlaneCoreAction i t (D k f) =
      ∑ l : SpaceIndex, (↑(realSpatialPlaneRotation i t l k) : ℂ) •
        D l (pairedPlaneCoreAction i t f) := by
  change fiberMap i t (orbitalPlanePullback i t (D k f)) =
    ∑ l : SpaceIndex, (↑(realSpatialPlaneRotation i t l k) : ℂ) •
      D l (fiberMap i t (orbitalPlanePullback i t f))
  rw [hOrbital, map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul, hFiber l]

set_option maxRecDepth 4096 in
theorem pairedPlaneCoreAction_position (i : SpaceIndex) (t : ℝ) (k : SpaceIndex)
    (C : ColorIndex 2) (f : SmoothCore 2) :
    pairedPlaneCoreAction i t (AlgebraData.position (N := 2) k C f) =
      ∑ l : SpaceIndex, (↑(realSpatialPlaneRotation i t l k) : ℂ) •
        AlgebraData.position (N := 2) l C (pairedPlaneCoreAction i t f) := by
  refine lift_orbital_column i t k f (fun l => AlgebraData.position (N := 2) l C)
    (orbitalPlanePullback_position i t k C f) ?_
  intro l g
  apply DFunLike.ext
  intro X
  let U : Fermion 2 →L[ℂ] Fermion 2 :=
    (planeFiber pairedAlgebraData i t).toContinuousLinearEquiv.toContinuousLinearMap
  change U ((↑(X (l, C)) : ℂ) • g X) = (↑(X (l, C)) : ℂ) • U (g X)
  exact map_smul U _ _

set_option maxRecDepth 4096 in
theorem pairedPlaneCoreAction_coordinateDerivative (i : SpaceIndex) (t : ℝ) (k : SpaceIndex)
    (C : ColorIndex 2) (f : SmoothCore 2) :
    pairedPlaneCoreAction i t (AlgebraData.coordinateDerivative (N := 2) k C f) =
      ∑ l : SpaceIndex, (↑(realSpatialPlaneRotation i t l k) : ℂ) •
        AlgebraData.coordinateDerivative (N := 2) l C (pairedPlaneCoreAction i t f) := by
  refine lift_orbital_column i t k f (fun l => AlgebraData.coordinateDerivative (N := 2) l C)
    (orbitalPlanePullback_coordinateDerivative i t k C f) ?_
  intro l g
  apply DFunLike.ext
  intro X
  let U : Fermion 2 →L[ℂ] Fermion 2 :=
    (planeFiber pairedAlgebraData i t).toContinuousLinearEquiv.toContinuousLinearMap
  change U (AlgebraData.coordinateDerivative (N := 2) l C g X) =
    AlgebraData.coordinateDerivative (N := 2) l C (fiberMap i t g) X
  simp only [AlgebraData.coordinateDerivative_apply]
  change U (fderiv ℝ (g : Boson 2 → Fermion 2) X (EuclideanSpace.single (l, C) 1)) =
    fderiv ℝ ((U.restrictScalars ℝ) ∘ (g : Boson 2 → Fermion 2)) X
      (EuclideanSpace.single (l, C) 1)
  rw [fderiv_comp X (U.restrictScalars ℝ).differentiableAt
    (g.contDiff.differentiable (by simp)).differentiableAt, ContinuousLinearMap.fderiv]
  rfl

#print axioms pairedPlaneCoreAction_position
#print axioms pairedPlaneCoreAction_coordinateDerivative
end
end FCP.BFSSP3AuxHardyG18HBD12
