import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD9OrbitalSmoothCorePullback

/-! The orbital pullback intertwines the literal coordinate derivatives. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD10
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8 FCP.BFSSP3AuxHardyG18HBD9
open scoped BigOperators

/-- The inverse orbital map takes a coordinate direction to the forward coefficient column. -/
theorem orbitalPlaneIsometry_symm_single (i : SpaceIndex) (t : ℝ)
    (k : SpaceIndex) (C : ColorIndex 2) :
    (orbitalPlaneIsometry i t).symm (EuclideanSpace.single (k, C) (1 : ℝ)) =
      ∑ l : SpaceIndex, realSpatialPlaneRotation i t l k •
        EuclideanSpace.single (l, C) (1 : ℝ) := by
  apply WithLp.ofLp_injective
  funext p
  obtain ⟨j, A⟩ := p
  let ev := EuclideanSpace.projₗ (𝕜 := ℝ) (j, A)
  change (orbitalPlaneIsometry i t).symm (EuclideanSpace.single (k, C) (1 : ℝ)) (j, A) =
    ev (∑ l : SpaceIndex, realSpatialPlaneRotation i t l k •
      EuclideanSpace.single (l, C) (1 : ℝ))
  rw [map_sum, orbitalPlaneIsometry_symm_apply]
  change (∑ l : SpaceIndex, realSpatialPlaneRotation i t j l *
      (EuclideanSpace.single (k, C) (1 : ℝ)) (l, A)) =
    ∑ l : SpaceIndex, realSpatialPlaneRotation i t l k *
      (EuclideanSpace.single (l, C) (1 : ℝ)) (j, A)
  by_cases h : A = C
  · subst A
    simp only [PiLp.single_apply, Prod.mk.injEq, eq_self, and_true, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · simp only [PiLp.single_apply, Prod.mk.injEq, h, and_false, ite_false, mul_zero,
      Finset.sum_const_zero]

set_option maxRecDepth 4096 in
theorem orbitalPlanePullback_coordinateDerivative (i : SpaceIndex) (t : ℝ) (k : SpaceIndex)
    (C : ColorIndex 2) (f : SmoothCore 2) :
    orbitalPlanePullback i t (AlgebraData.coordinateDerivative (N := 2) k C f) =
      ∑ l : SpaceIndex, (↑(realSpatialPlaneRotation i t l k) : ℂ) •
        AlgebraData.coordinateDerivative (N := 2) l C (orbitalPlanePullback i t f) := by
  apply DFunLike.ext
  intro X
  let ev : SmoothCore 2 →ₗ[ℂ] Fermion 2 :=
    { toFun := fun g => g X
      map_add' := fun g h => rfl
      map_smul' := fun c g => rfl }
  let P := orbitalPlanePullback i t
  let R := orbitalPlaneIsometry i t
  let L : Boson 2 →L[ℝ] Boson 2 := R.toContinuousLinearEquiv.toContinuousLinearMap
  let e : Boson 2 := EuclideanSpace.single (k, C) 1
  let D := fderiv ℝ (f : Boson 2 → Fermion 2) (R X)
  let T : Boson 2 →L[ℝ] Fermion 2 := D.comp L
  have hfun : (P f : Boson 2 → Fermion 2) = (f : Boson 2 → Fermion 2) ∘ L :=
    funext (orbitalPlanePullback_apply i t f)
  have hchain : fderiv ℝ (P f : Boson 2 → Fermion 2) X = T := by
    rw [hfun, fderiv_comp X (f.contDiff.differentiable (by simp)).differentiableAt
      L.differentiableAt, ContinuousLinearMap.fderiv]
    rfl
  change P (AlgebraData.coordinateDerivative (N := 2) k C f) X =
    ev (∑ l : SpaceIndex, (↑(realSpatialPlaneRotation i t l k) : ℂ) •
      AlgebraData.coordinateDerivative (N := 2) l C (P f))
  rw [map_sum]
  change P (AlgebraData.coordinateDerivative (N := 2) k C f) X =
    ∑ l : SpaceIndex, (↑(realSpatialPlaneRotation i t l k) : ℂ) •
      (AlgebraData.coordinateDerivative (N := 2) l C (P f)) X
  calc
    _ = AlgebraData.coordinateDerivative (N := 2) k C f (R X) :=
      orbitalPlanePullback_apply i t _ X
    _ = D e := AlgebraData.coordinateDerivative_apply k C f (R X)
    _ = T (R.symm e) := by
      change D e = D (R (R.symm e))
      rw [R.apply_symm_apply]
    _ = _ := by
      have he : R.symm e = ∑ l : SpaceIndex, realSpatialPlaneRotation i t l k •
          EuclideanSpace.single (l, C) (1 : ℝ) :=
        orbitalPlaneIsometry_symm_single i t k C
      rw [he, map_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [map_smul, AlgebraData.coordinateDerivative_apply, hchain]
      exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _

#print axioms orbitalPlaneIsometry_symm_single
#print axioms orbitalPlanePullback_coordinateDerivative
end
end FCP.BFSSP3AuxHardyG18HBD10
