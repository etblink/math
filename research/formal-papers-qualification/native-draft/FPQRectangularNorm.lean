import FPQRectangular
import FPQPolarCore

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct

namespace FPQRectangularNorm
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem isometry_norm_le_one (J : E →L[ℝ] F) (hJ : Isometry J) : ‖J‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num)
  intro x hx
  simpa [dist_eq_norm, hx] using (hJ.dist_eq x 0).le

theorem complement_norm_le_one [CompleteSpace E] [CompleteSpace F]
    (J : E →L[ℝ] F) (hJ : Isometry J) : ‖1 - J.comp J.adjoint‖ ≤ 1 := by
  have hJJ := J.isometry_iff_adjoint_comp_self.mp hJ
  have hJx (x : E) : J.adjoint (J x) = x := by
    have h := congrArg (fun T : E →L[ℝ] E => T x) hJJ
    exact h
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro y
  change ‖y - J (J.adjoint y)‖ ≤ 1 * ‖y‖
  rw [one_mul]
  have ho : ⟪y - J (J.adjoint y), J (J.adjoint y)⟫_ℝ = 0 := by
    rw [← J.adjoint_inner_left, map_sub, hJx, sub_self, inner_zero_left]
  have hs := norm_add_sq_real (y - J (J.adjoint y)) (J (J.adjoint y))
  rw [sub_add_cancel, ho] at hs
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  nlinarith [sq_nonneg ‖J (J.adjoint y)‖]

theorem coercive_vector_lower (B : E →L[ℝ] E) {b : ℝ}
    (hb : ∀ x : E, ‖x‖ = 1 → b ≤ ⟪x, B x⟫_ℝ) (x : E) :
    b * ‖x‖ ≤ ‖B x‖ := by
  by_cases hz : ‖x‖ = 0
  · simp [hz]
  have hp : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  let u : E := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
    exact inv_mul_cancel₀ hz
  have h := (hb u hu).trans (real_inner_le_norm u (B u))
  rw [hu, one_mul] at h
  dsimp [u] at h
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    ← div_eq_inv_mul] at h
  exact (le_div_iff₀ hp).mp h

/-- Avoid constructing the inverse: take adjoints and use coercivity pointwise. -/
theorem coercive_right_factor_bound [CompleteSpace E] [CompleteSpace F]
    (D : E →L[ℝ] F) (B : E →L[ℝ] E) {b δ : ℝ}
    (hbpos : 0 < b) (hδ : 0 ≤ δ) (hB : B.adjoint = B)
    (hb : ∀ x : E, ‖x‖ = 1 → b ≤ ⟪x, B x⟫_ℝ)
    (hDB : ‖D.comp B‖ ≤ δ) : ‖D‖ ≤ δ / b := by
  have hn : ‖D.adjoint‖ = ‖D‖ := LinearIsometryEquiv.norm_map _ D
  have hnDB : ‖(D.comp B).adjoint‖ = ‖D.comp B‖ := LinearIsometryEquiv.norm_map _ _
  rw [← hn]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hδ hbpos.le)
  intro y hy
  apply (le_div_iff₀ hbpos).2
  calc
    ‖D.adjoint y‖ * b = b * ‖D.adjoint y‖ := mul_comm _ _
    _ ≤ ‖B (D.adjoint y)‖ := coercive_vector_lower B hb _
    _ = ‖(D.comp B).adjoint y‖ := by
      simp only [ContinuousLinearMap.adjoint_comp, hB, ContinuousLinearMap.comp_apply]
    _ ≤ δ := by
      have h := (D.comp B).adjoint.le_of_opNorm_le (hnDB.trans_le hDB) y
      simpa [hy] using h

#print axioms FPQRectangularNorm.isometry_norm_le_one
#print axioms FPQRectangularNorm.complement_norm_le_one
#print axioms FPQRectangularNorm.coercive_vector_lower
#print axioms FPQRectangularNorm.coercive_right_factor_bound
end FPQRectangularNorm
