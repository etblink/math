import Mathlib.Analysis.InnerProductSpace.Spectrum
import FPQPolarThreshold

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct BigOperators

namespace FPQPositiveFactor
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

/-- A positive symmetric factor with a vector lower bound has the same quadratic lower bound. -/
theorem quadratic_lower_of_positive_vector_lower
    (B : E →L[ℝ] E) {b : ℝ}
    (hB : B.adjoint = B)
    (hpos : ∀ x : E, 0 ≤ ⟪x, B x⟫_ℝ)
    (hv : ∀ x : E, b * ‖x‖ ≤ ‖B x‖) (x : E) :
    b * ‖x‖ ^ 2 ≤ ⟪x, B x⟫_ℝ := by
  classical
  have hs : B.toLinearMap.IsSymmetric := by
    intro u v
    change ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ
    rw [← B.adjoint_inner_right, hB]
  let e := hs.eigenvectorBasis (n := Module.finrank ℝ E) rfl
  let eigenvalues := hs.eigenvalues (n := Module.finrank ℝ E) rfl
  have he (i : Fin (Module.finrank ℝ E)) : B (e i) = eigenvalues i • e i :=
    hs.apply_eigenvectorBasis rfl i
  have hl (i : Fin (Module.finrank ℝ E)) : b ≤ eigenvalues i := by
    have hn := e.norm_eq_one i
    have hp := hpos (e i)
    rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, hn] at hp
    have hnon : 0 ≤ eigenvalues i := by linarith
    have h := hv (e i)
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnon, hn, mul_one, mul_one] at h
    exact h
  have hcoord (i : Fin (Module.finrank ℝ E)) :
      ⟪e i, B x⟫_ℝ = eigenvalues i * ⟪e i, x⟫_ℝ := by
    rw [← B.adjoint_inner_left, hB, he, real_inner_smul_left]
  calc
    b * ‖x‖ ^ 2 = ∑ i, b * ⟪e i, x⟫_ℝ ^ 2 := by
      rw [← e.sum_sq_inner_right x, Finset.mul_sum]
    _ ≤ ∑ i, eigenvalues i * ⟪e i, x⟫_ℝ ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hl i) (sq_nonneg _)
    _ = ⟪x, B x⟫_ℝ := by
      rw [← e.sum_inner_mul_inner x (B x)]
      apply Finset.sum_congr rfl
      intro i _
      rw [hcoord, real_inner_comm x (e i)]
      ring

#print axioms FPQPositiveFactor.quadratic_lower_of_positive_vector_lower
end FPQPositiveFactor
