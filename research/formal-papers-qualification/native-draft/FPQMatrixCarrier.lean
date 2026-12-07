import FPQReadoutNorm
import Mathlib.Analysis.Normed.Lp.Matrix

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct BigOperators
open Matrix

namespace FPQMatrixCarrier

abbrev V := EuclideanSpace ℝ (Fin 16)
abbrev F := EuclideanSpace ℝ (Fin 16 × Fin 16)

/-- Coordinates are matrix entries divided by four, so the ordinary Euclidean
norm on F is the normalized Hilbert-Schmidt norm of the represented matrix. -/
noncomputable def matrixOf : F →ₗ[ℝ] Matrix (Fin 16) (Fin 16) ℝ where
  toFun y := fun i j => 4 * y (i, j)
  map_add' x y := by
    ext i j
    change 4 * (x (i,j) + y (i,j)) = 4 * x (i,j) + 4 * y (i,j)
    ring
  map_smul' c y := by
    ext i j
    change 4 * (c * y (i,j)) = c * (4 * y (i,j))
    ring

/-- Realize the normalized coordinates as the usual Euclidean matrix action. -/
noncomputable def realization : F →L[ℝ] (V →L[ℝ] V) :=
  ((LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] V) ≃ₗ[ℝ] (V →L[ℝ] V)).toLinearMap.comp
    ((Matrix.toEuclideanLin : Matrix (Fin 16) (Fin 16) ℝ ≃ₗ[ℝ] (V →ₗ[ℝ] V)).toLinearMap.comp
      matrixOf)).toContinuousLinearMap

theorem realization_column (y : F) (i j : Fin 16) :
    (realization y (EuclideanSpace.basisFun (Fin 16) ℝ j)) i = 4 * y (i,j) := by
  change (Matrix.toEuclideanLin (matrixOf y)
    (EuclideanSpace.basisFun (Fin 16) ℝ j)) i = _
  rw [EuclideanSpace.basisFun_apply]
  change (Matrix.toLpLin 2 2 (matrixOf y) (EuclideanSpace.single j 1)) i = _
  rw [Matrix.toLpLin_apply]
  change (matrixOf y *ᵥ fun k => (EuclideanSpace.single j (1 : ℝ)) k) i = _
  simp only [Matrix.mulVec, dotProduct, PiLp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

theorem normalized_column_sum (y : F) :
    ∑ j, ‖realization y (EuclideanSpace.basisFun (Fin 16) ℝ j)‖ ^ 2 = 16 * ‖y‖ ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq, realization_column]
  calc
    (∑ j : Fin 16, ∑ i : Fin 16, (4 * y (i,j)) ^ 2) =
        ∑ j : Fin 16, ∑ i : Fin 16, 16 * (y (i,j)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = 16 * ∑ j : Fin 16, ∑ i : Fin 16, (y (i,j)) ^ 2 := by
          simp only [Finset.mul_sum]
    _ = 16 * ∑ p : Fin 16 × Fin 16, (y p) ^ 2 := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]

#print axioms FPQMatrixCarrier.realization_column
#print axioms FPQMatrixCarrier.normalized_column_sum
end FPQMatrixCarrier
