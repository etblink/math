import FPQPolarExistence
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct

namespace FPQGap
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A perturbation of an isometric reference has a vector lower bound. -/
theorem vector_lower_of_isometric_reference (H S : V →L[ℝ] V) {r : ℝ}
    (hH : Isometry H) (hr : ‖S - H‖ ≤ r) (v : V) :
    (1 - r) * ‖v‖ ≤ ‖S v‖ := by
  have hn : ‖H v‖ = ‖v‖ := by
    simpa [dist_eq_norm] using hH.dist_eq v 0
  have h₁ := (S - H).le_of_opNorm_le hr v
  change ‖S v - H v‖ ≤ r * ‖v‖ at h₁
  have h₂ := norm_sub_le (S v) (S v - H v)
  rw [sub_sub_cancel, hn] at h₂
  rw [sub_mul, one_mul]
  linarith

/-- A single bound controls every operator on the straight interpolation. -/
theorem interpolation_vector_lower (H K : V →L[ℝ] V) {r t : ℝ}
    (hH : Isometry H) (hr : ‖K - H‖ ≤ r) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (v : V) :
    (1 - r) * ‖v‖ ≤ ‖(H + t • (K - H)) v‖ := by
  apply vector_lower_of_isometric_reference H _ hH _ v
  have hdiff : H + t • (K - H) - H = t • (K - H) := by abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  calc
    t * ‖K - H‖ ≤ 1 * ‖K - H‖ :=
      mul_le_mul_of_nonneg_right ht' (norm_nonneg _)
    _ ≤ r := by simpa using hr

/-- A vector lower bound excludes real eigenvalues from the open gap. -/
theorem eigenvalue_abs_lower (S : V →L[ℝ] V) {g μ : ℝ}
    (h : ∀ v : V, g * ‖v‖ ≤ ‖S v‖) {v : V}
    (hv : v ≠ 0) (he : S v = μ • v) : g ≤ |μ| := by
  have hh := h v
  rw [he, norm_smul, Real.norm_eq_abs] at hh
  by_contra! hbad
  exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_right hbad (norm_pos_iff.mpr hv))

#print axioms FPQGap.vector_lower_of_isometric_reference
#print axioms FPQGap.interpolation_vector_lower
#print axioms FPQGap.eigenvalue_abs_lower
end FPQGap
