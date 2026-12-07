import FPQGammaCoordinates

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct BigOperators

namespace FPQGammaFrame
open FPQMatrixCarrier FPQGammaCoordinates

abbrev E := EuclideanSpace ℝ (Fin 9)

/-- Linear extension of the nine original normalized Gamma generators. -/
noncomputable def frameLinear : E →ₗ[ℝ] F where
  toFun u := ∑ a, u a • gammaCoords a
  map_add' u v := by
    change (∑ a, (u a + v a) • gammaCoords a) =
      (∑ a, u a • gammaCoords a) + ∑ a, v a • gammaCoords a
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' c u := by
    change (∑ a, (c * u a) • gammaCoords a) =
      c • ∑ a, u a • gammaCoords a
    simp only [Finset.smul_sum, smul_smul]

noncomputable def frame : E →L[ℝ] F := frameLinear.toContinuousLinearMap

theorem frame_apply (u : E) : frame u = ∑ a, u a • gammaCoords a := rfl

theorem frame_isometry : Isometry frame := by
  apply (AddMonoidHomClass.isometry_iff_norm frame).2
  intro u
  have h : ‖frame u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frame_apply,
      gamma_coords_orthonormal.inner_sum, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro a _
    simp [pow_two]
  exact le_antisymm
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h.ge)

theorem frame_matrix (u : E) :
    matrixOf (frame u) = ∑ a, u a • gammaMatrix a := by
  rw [frame_apply, map_sum]
  simp only [map_smul, matrixOf_gamma]

theorem frame_matrix_symmetric (u : E) : (matrixOf (frame u)).IsSymm := by
  change (matrixOf (frame u)).transpose = matrixOf (frame u)
  rw [frame_matrix]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  have h := congrArg (fun M : Matrix (Fin 16) (Fin 16) ℝ => M i j) (gamma_matrix_symmetric a)
  change gammaMatrix a j i = gammaMatrix a i j at h
  rw [h]

#print axioms FPQGammaFrame.frame_apply
#print axioms FPQGammaFrame.frame_isometry
#print axioms FPQGammaFrame.frame_matrix
#print axioms FPQGammaFrame.frame_matrix_symmetric
end FPQGammaFrame
