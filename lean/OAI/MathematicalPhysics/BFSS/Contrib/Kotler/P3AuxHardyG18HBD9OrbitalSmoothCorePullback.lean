import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD8OrbitalPlaneIsometry

/-! Precomposition by the original orbital isometry on the literal smooth core. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD9
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8
open scoped BigOperators

private def pullbackAlong (R : Boson 2 ≃ₗᵢ[ℝ] Boson 2) :
    SmoothCore 2 →ₗ[ℂ] SmoothCore 2 where
  toFun f := {
    toFun := fun X => f (R X)
    contDiff' := f.contDiff.comp R.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    hasCompactSupport' := f.hasCompactSupport.comp_homeomorph R.toHomeomorph
    tsupport_subset' := by intro X hX; trivial
  }
  map_add' f g := by
    apply DFunLike.ext
    intro X
    rfl
  map_smul' c f := by
    apply DFunLike.ext
    intro X
    rfl

/-- The orbital pullback maps the original smooth compactly supported test functions onto themselves. -/
def orbitalPlanePullback (i : SpaceIndex) (t : ℝ) :
    SmoothCore 2 ≃ₗ[ℂ] SmoothCore 2 := by
  let R := orbitalPlaneIsometry i t
  refine LinearEquiv.ofLinearMap (pullbackAlong R) (pullbackAlong R.symm) ?_ ?_
  · apply LinearMap.ext
    intro f
    apply DFunLike.ext
    intro X
    change f (R.symm (R X)) = f X
    rw [R.symm_apply_apply]
  · apply LinearMap.ext
    intro f
    apply DFunLike.ext
    intro X
    change f (R (R.symm X)) = f X
    rw [R.apply_symm_apply]

theorem orbitalPlanePullback_apply (i : SpaceIndex) (t : ℝ) (f : SmoothCore 2) (X : Boson 2) :
    orbitalPlanePullback i t f X = f (orbitalPlaneIsometry i t X) :=
  rfl

theorem orbitalPlanePullback_symm_apply (i : SpaceIndex) (t : ℝ)
    (f : SmoothCore 2) (X : Boson 2) :
    (orbitalPlanePullback i t).symm f X = f ((orbitalPlaneIsometry i t).symm X) :=
  rfl

set_option maxRecDepth 4096 in
/-- Conjugating the literal position operator uses the forward spatial column on the same color. -/
theorem orbitalPlanePullback_position (i : SpaceIndex) (t : ℝ) (k : SpaceIndex)
    (C : ColorIndex 2) (f : SmoothCore 2) :
    orbitalPlanePullback i t (AlgebraData.position (N := 2) k C f) =
      ∑ l : SpaceIndex, (↑(realSpatialPlaneRotation i t l k) : ℂ) •
        AlgebraData.position (N := 2) l C (orbitalPlanePullback i t f) := by
  apply DFunLike.ext
  intro X
  let ev : SmoothCore 2 →ₗ[ℂ] Fermion 2 :=
    { toFun := fun h => h X
      map_add' := fun h g => rfl
      map_smul' := fun c h => rfl }
  change orbitalPlanePullback i t (AlgebraData.position (N := 2) k C f) X =
    ev (∑ l : SpaceIndex, (↑(realSpatialPlaneRotation i t l k) : ℂ) •
      AlgebraData.position (N := 2) l C (orbitalPlanePullback i t f))
  rw [map_sum]
  let R := orbitalPlaneIsometry i t
  change (↑(R X (k, C)) : ℂ) • f (R X) =
    ∑ l : SpaceIndex, (↑(realSpatialPlaneRotation i t l k) : ℂ) •
      ((↑(X (l, C)) : ℂ) • f (R X))
  have hcoord : R X (k, C) =
      ∑ l : SpaceIndex, realSpatialPlaneRotation i t l k * X (l, C) :=
    orbitalPlaneIsometry_apply i t X k C
  have hcast :
      (↑(∑ l : SpaceIndex, realSpatialPlaneRotation i t l k * X (l, C)) : ℂ) =
        ∑ l : SpaceIndex, (↑(realSpatialPlaneRotation i t l k * X (l, C)) : ℂ) :=
    map_sum Complex.ofRealHom
      (fun l : SpaceIndex => realSpatialPlaneRotation i t l k * X (l, C)) Finset.univ
  rw [hcoord, hcast, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro l _
  rw [Complex.ofReal_mul, mul_smul]

#print axioms orbitalPlanePullback_apply
#print axioms orbitalPlanePullback_symm_apply
#print axioms orbitalPlanePullback_position
end
end FCP.BFSSP3AuxHardyG18HBD9
