import Mathlib

/-! LOCAL CANDIDATE, not qualified. **Smooth homogeneous families, generic.** If `A(t x) = t^d A(x)` for `t > 0` and `A` is smooth, then `A`, its first and its second derivatives
are bounded by `C r^d`, `C r^(d-1)`, `C r^(d-2)`. Compactness of the unit sphere only: no coefficient of a polynomial is looked at. -/
set_option autoImplicit false

namespace FCP.Homogeneous
noncomputable section
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Homogeneous of degree `d` for positive factors. -/
def Hom (d : ℕ) (A : E → W) : Prop := ∀ t : ℝ, 0 < t → ∀ x, A (t • x) = t ^ d • A x

theorem Hom.bound [ProperSpace E] {d : ℕ} {A : E → W} (h : Hom d A) (hc : Continuous A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≠ 0, ‖A x‖ ≤ C * ‖x‖ ^ d := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have h2 := h ‖x‖ hr (‖x‖⁻¹ • x)
  rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul] at h2
  rw [h2, norm_smul, norm_pow, norm_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC _ h1).trans (le_max_left _ _)) (by positivity)

/-- The derivative in a fixed direction is homogeneous of one degree less. -/
theorem Hom.deriv {d : ℕ} {A : E → W} (h : Hom (d + 1) A) (hd : Differentiable ℝ A) (v : E) : Hom d fun x => fderiv ℝ A x v := fun t ht x => by
  have h1 : HasFDerivAt (fun y => A (t • y)) ((fderiv ℝ A (t • x)).comp (t • ContinuousLinearMap.id ℝ E)) x := (hd (t • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul t)
  have h2 : HasFDerivAt (fun y => A (t • y)) (t ^ (d + 1) • fderiv ℝ A x) x := by
    rw [funext (h t ht)]; exact (hd x).hasFDerivAt.const_smul _
  have h3 := congrArg (fun T : E →L[ℝ] W => T v) (h1.unique h2)
  have h4 : t • fderiv ℝ A (t • x) v = t ^ (d + 1) • fderiv ℝ A x v := by simpa using h3
  change fderiv ℝ A (t • x) v = t ^ d • fderiv ℝ A x v
  rw [pow_succ', mul_smul] at h4
  exact smul_right_injective W ht.ne' h4

theorem deriv_smooth {A : E → W} (hA : ContDiff ℝ (⊤ : ℕ∞) A) (v : E) : ContDiff ℝ (⊤ : ℕ∞) fun x => fderiv ℝ A x v := (hA.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

/-- **The three bounds**, for finitely many directions, with one constant. -/
theorem Hom.bounds [ProperSpace E] {κ : Type*} [Fintype κ] (v : κ → E) {d : ℕ} {A : E → W} (h : Hom (d + 2) A) (hA : ContDiff ℝ (⊤ : ℕ∞) A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≠ 0, ‖A x‖ ≤ C * ‖x‖ ^ (d + 2) ∧ ∀ p, ‖fderiv ℝ A x (v p)‖ ≤ C * ‖x‖ ^ (d + 1) ∧ ‖fderiv ℝ (fun y => fderiv ℝ A y (v p)) x (v p)‖ ≤ C * ‖x‖ ^ d := by
  have s1 := fun p => deriv_smooth hA (v p)
  have h1 := fun p => Hom.deriv (d := d + 1) h (hA.differentiable (by simp)) (v p)
  obtain ⟨C₀, c0, b0⟩ := h.bound hA.continuous
  choose C₁ c1 b1 using fun p => (h1 p).bound (s1 p).continuous
  choose C₂ c2 b2 using fun p => (Hom.deriv (h1 p) ((s1 p).differentiable (by simp)) (v p)).bound (deriv_smooth (s1 p) (v p)).continuous
  have n1 := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => c1 p
  have n2 := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => c2 p
  refine ⟨C₀ + ∑ p, C₁ p + ∑ p, C₂ p, by positivity, fun x hx => ⟨(b0 x hx).trans ?_, fun p => ⟨(b1 p x hx).trans ?_, (b2 p x hx).trans ?_⟩⟩⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by linarith [Finset.single_le_sum (fun q _ => c1 q) (Finset.mem_univ p)]) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by linarith [Finset.single_le_sum (fun q _ => c2 q) (Finset.mem_univ p)]) (by positivity)

#print axioms Hom.deriv
#print axioms Hom.bounds
end
end FCP.Homogeneous
