import Mathlib

/-! LOCAL CANDIDATE, not qualified. The radial factor `c(r) = e^{ikr} χ(r/L)` and its bounds. `χ` is fixed; its two constants come from compactness. The dependence on `k` and `L` is explicit. -/
set_option autoImplicit false

namespace FCP.Cutoff
noncomputable section
open Complex

def χ (t : ℝ) : ℝ := Real.smoothTransition (4 * t - 2) * Real.smoothTransition (4 - t)

theorem χ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ := by
  unfold χ
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem χ_nonneg (t : ℝ) : 0 ≤ χ t := mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
theorem χ_le (t : ℝ) : χ t ≤ 1 := (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)
theorem χ_one {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 3) : χ t = 1 := by
  unfold χ; rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le (by linarith), one_mul]
theorem χ_low {t : ℝ} (h : t ≤ 1 / 2) : χ t = 0 := by unfold χ; rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
theorem χ_high {t : ℝ} (h : 4 ≤ t) : χ t = 0 := by unfold χ; rw [Real.smoothTransition.zero_of_nonpos (x := 4 - t) (by linarith), mul_zero]

theorem χ_support : HasCompactSupport χ := HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 4)) fun t ht => by
  constructor
  · by_contra h; exact ht (χ_low (not_le.mp h).le)
  · by_contra h; exact ht (χ_high (not_le.mp h).le)

theorem χ_bounds : ∃ a₁ a₂ : ℝ, 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ ∀ t, |deriv χ t| ≤ a₁ ∧ |deriv (deriv χ) t| ≤ a₂ := by
  have h1 : Continuous (deriv χ) := χ_smooth.continuous_deriv (by simp)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (deriv χ) := (contDiff_infty_iff_deriv.mp χ_smooth).2
  obtain ⟨a₁, h3⟩ := h1.bounded_above_of_compact_support χ_support.deriv
  obtain ⟨a₂, h4⟩ := (h2.continuous_deriv (by simp)).bounded_above_of_compact_support χ_support.deriv.deriv
  exact ⟨a₁, a₂, (norm_nonneg _).trans (h3 0), (norm_nonneg _).trans (h4 0), fun t => ⟨h3 t, h4 t⟩⟩

def c (k L r : ℝ) : ℂ := exp (I * (k * r : ℝ)) * (χ (r / L) : ℝ)
def c' (k L r : ℝ) : ℂ := exp (I * (k * r : ℝ)) * (I * k * (χ (r / L) : ℝ) + (deriv χ (r / L) / L : ℝ))
def c'' (k L r : ℝ) : ℂ := exp (I * (k * r : ℝ)) * (I * k * (I * k * (χ (r / L) : ℝ) + (deriv χ (r / L) / L : ℝ)) + (I * k * (deriv χ (r / L) / L : ℝ) + (deriv (deriv χ) (r / L) / L / L : ℝ)))

theorem phase (k r : ℝ) : HasDerivAt (fun r : ℝ => exp (I * (k * r : ℝ))) (exp (I * (k * r : ℝ)) * (I * k)) r := by
  have h1 : HasDerivAt (fun r : ℝ => ((k * r : ℝ) : ℂ)) (k : ℂ) r := by simpa using ((hasDerivAt_id r).const_mul k).ofReal_comp
  exact (h1.const_mul I).cexp

theorem scaled {f : ℝ → ℝ} (hf : Differentiable ℝ f) (L r : ℝ) : HasDerivAt (fun r : ℝ => ((f (r / L) : ℝ) : ℂ)) ((deriv f (r / L) / L : ℝ) : ℂ) r := by
  have h := ((hf (r / L)).hasDerivAt.comp r ((hasDerivAt_id r).div_const L)).ofReal_comp
  convert h using 1
  · rfl
  · congr 1; ring

theorem c_deriv (k L r : ℝ) : HasDerivAt (c k L) (c' k L r) r := by
  have h := (phase k r).mul (scaled (χ_smooth.differentiable (by simp)) L r)
  convert h using 1
  · rfl
  · unfold c'; ring

theorem c'_deriv (k L r : ℝ) : HasDerivAt (c' k L) (c'' k L r) r := by
  have h2 : Differentiable ℝ (deriv χ) := (contDiff_infty_iff_deriv.mp χ_smooth).2.differentiable (by simp)
  have h3 : HasDerivAt (fun r : ℝ => ((deriv χ (r / L) / L : ℝ) : ℂ)) ((deriv (deriv χ) (r / L) / L / L : ℝ) : ℂ) r := by
    have h := (scaled h2 L r).div_const (L : ℂ)
    convert h using 1
    · funext r; push_cast; rfl
    · push_cast; rfl
  have h := (phase k r).mul (((scaled (χ_smooth.differentiable (by simp)) L r).const_mul (I * k)).add h3)
  convert h using 1
  · rfl
  · unfold c''; simp only [Pi.add_apply]; ring

theorem phase_norm (k r : ℝ) : ‖exp (I * (k * r : ℝ))‖ = 1 := by rw [mul_comm]; exact norm_exp_ofReal_mul_I _

theorem c_norm (k L r : ℝ) : ‖c k L r‖ = χ (r / L) := by unfold c; rw [norm_mul, phase_norm, one_mul, norm_real, Real.norm_of_nonneg (χ_nonneg _)]
theorem c_le (k L r : ℝ) : ‖c k L r‖ ≤ 1 := (c_norm k L r).trans_le (χ_le _)

theorem c'_le {a₁ a₂ : ℝ} (ha : ∀ t, |deriv χ t| ≤ a₁ ∧ |deriv (deriv χ) t| ≤ a₂) (k : ℝ) {L : ℝ} (hL : 1 ≤ L) (r : ℝ) : ‖c' k L r‖ ≤ |k| + a₁ := by
  have h0 : 0 ≤ a₁ := (abs_nonneg _).trans (ha 0).1
  unfold c'
  rw [norm_mul, phase_norm, one_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (χ_nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (χ_le _)
  · rw [norm_real, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ L)]
    exact (div_le_div_of_nonneg_right (ha _).1 (by linarith)).trans (div_le_self h0 hL)

theorem c''_le {a₁ a₂ : ℝ} (ha : ∀ t, |deriv χ t| ≤ a₁ ∧ |deriv (deriv χ) t| ≤ a₂) (k : ℝ) {L : ℝ} (hL : 1 ≤ L) (r : ℝ) : ‖c'' k L r + (2 * (k ^ 2 / 2)) • c k L r‖ ≤ (2 * |k| * a₁ + a₂) / L := by
  have h0 : 0 ≤ a₂ := (abs_nonneg _).trans (ha 0).2
  have hL0 : 0 < L := by linarith
  have e : c'' k L r + (2 * (k ^ 2 / 2)) • c k L r = exp (I * (k * r : ℝ)) * (2 * I * k * (deriv χ (r / L) / L : ℝ) + (deriv (deriv χ) (r / L) / L / L : ℝ)) := by
    unfold c'' c
    rw [real_smul]; push_cast
    linear_combination (exp (I * (k * r)) * (k : ℂ) ^ 2 * (χ (r / L) : ℂ)) * I_sq
  rw [e, norm_mul, phase_norm, one_mul]
  refine (norm_add_le _ _).trans ?_
  have b1 : ‖2 * I * k * ((deriv χ (r / L) / L : ℝ) : ℂ)‖ ≤ 2 * |k| * a₁ / L := by
    rw [norm_mul, norm_mul, norm_mul, norm_I, mul_one, norm_real, norm_real, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg hL0.le, RCLike.norm_ofNat, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ha _).1 (by positivity)) hL0.le
  have b2 : ‖((deriv (deriv χ) (r / L) / L / L : ℝ) : ℂ)‖ ≤ a₂ / L := by
    rw [norm_real, norm_div, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hL0.le]
    exact div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right (ha _).2 hL0.le).trans (div_le_self h0 hL)) hL0.le
  rw [add_div]; exact add_le_add b1 b2

#print axioms χ_bounds
#print axioms c'_deriv
#print axioms c''_le
end
end FCP.Cutoff
