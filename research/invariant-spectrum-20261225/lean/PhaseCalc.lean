import PotentialCalc
import PairLevels

/-! LOCAL CANDIDATE, not qualified. Obligation S6 and the scalar part of S8.

`G = V/(√2 r)`, `u = e^{-G} c(r)`. For every `x ≠ 0`
`-½Δu + (V - 8√2 r - κ) u = e^{-G} [ -½(c'' + 2κ c) - 13 c'/r + 3 G c'/r - 16 G c/r² + ρ c ]`, `ρ = (7/4)V²/r⁴ - 3 det M/r²`.
The term `8√2 r`, half the Laplacian of `G`, cancels the lowest fermion level. -/
set_option autoImplicit false

namespace FCP.PhaseCalc
noncomputable section
open LineCalc PotentialCalc PairLevels Finset
local notation "B" => EuclideanSpace ℝ (Fin 9 × Fin 3)

theorem V_nonneg' (x : B) : 0 ≤ V x := by rw [← V_eq]; exact ColourNet.V_nonneg x

def G (x : B) : ℝ := μ * (V x / ‖x‖)
def G₁ (p : Fin 9 × Fin 3) (x : B) : ℝ := μ * (V₁ p x / ‖x‖ - V x * x p / ‖x‖ ^ 3)
def G₂ (p : Fin 9 × Fin 3) (x : B) : ℝ := μ * (V₂ p x / ‖x‖ - 2 * V₁ p x * x p / ‖x‖ ^ 3 - V x / ‖x‖ ^ 3 + 3 * V x * x p ^ 2 / ‖x‖ ^ 5)

theorem G_nonneg (x : B) : 0 ≤ G x := mul_nonneg μ_pos.le (div_nonneg (V_nonneg' x) (norm_nonneg _))

theorem inv_D2 : D2 (fun x : B => 1 / ‖x‖) (fun p x => -(x p / ‖x‖ ^ 3)) (fun p x => -(1 / ‖x‖ ^ 3) + 3 * x p ^ 2 / ‖x‖ ^ 5) := fun p => by
  have h := radial (ι := Fin 9 × Fin 3) (φ := fun r : ℝ => 1 / r) (φ' := fun r => -(1 / r ^ 2)) (φ'' := fun r => 2 / r ^ 3)
    (fun r hr => by convert (hasDerivAt_inv hr.ne') using 1 <;> simp [one_div])
    (fun r hr => by
      convert ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne')).neg using 1
      · funext t; simp [one_div]
      · field_simp; push_cast; ring) p
  refine ⟨h.1.congr fun x hx => ?_, fun x hx => ?_⟩
  · have := norm_ne_zero_iff.mpr hx; simp only [smul_eq_mul]; field_simp
  · have h1 : ∀ y : B, y ≠ 0 → (y p / ‖y‖) • (-(1 / ‖y‖ ^ 2)) = -(y p / ‖y‖ ^ 3) := fun y hy => by
      have := norm_ne_zero_iff.mpr hy; simp only [smul_eq_mul]; field_simp
    have hr := norm_ne_zero_iff.mpr hx
    have h2 := (h.2 x hx).congr_of_eventuallyEq (f₁ := fun t : ℝ => -((x + t • e p) p / ‖x + t • e p‖ ^ 3)) (by
      have hc : ContinuousAt (fun t : ℝ => x + t • e p) 0 := by fun_prop
      filter_upwards [hc.eventually_ne (by simpa using hx)] with t ht
      exact (h1 _ ht).symm)
    convert h2 using 1
    simp only [smul_eq_mul]; field_simp; ring

theorem G_D2 : D2 G G₁ G₂ := fun p => by
  have h := (V_D2.bilin (ContinuousLinearMap.mul ℝ ℝ) inv_D2) p
  have hc := D1.const (p := p) (ι := Fin 9 × Fin 3) μ
  refine ⟨?_, ?_⟩
  · have h1 := hc.mul h.1
    have e1 : (fun x : B => μ * (ContinuousLinearMap.mul ℝ ℝ (V x)) (1 / ‖x‖)) = G := by funext x; unfold G; simp [div_eq_mul_inv]
    rw [e1] at h1
    exact h1.congr fun x _ => by unfold G₁; simp only [ContinuousLinearMap.mul_apply']; ring
  · have h1 := hc.mul h.2
    have e1 : (fun x : B => μ * ((ContinuousLinearMap.mul ℝ ℝ (V₁ p x)) (1 / ‖x‖) + (ContinuousLinearMap.mul ℝ ℝ (V x)) (-(x p / ‖x‖ ^ 3)))) = G₁ p := by
      funext x; unfold G₁; simp only [ContinuousLinearMap.mul_apply']; ring
    rw [e1] at h1
    exact h1.congr fun x _ => by unfold G₂; simp only [ContinuousLinearMap.mul_apply', smul_eq_mul]; ring

theorem sum_sq (x : B) : ∑ p, x p ^ 2 = ‖x‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; exact sum_congr rfl fun p _ => by rw [Real.norm_eq_abs, sq_abs]

theorem card_ι : (univ : Finset (Fin 9 × Fin 3)).card = 27 := by simp

/-- `Σ x_p ∂_p G = 3 G`. -/
theorem G_euler {x : B} (hx : x ≠ 0) : ∑ p, x p * G₁ p x = 3 * G x := by
  have hr := norm_ne_zero_iff.mpr hx
  have h : ∀ p, x p * G₁ p x = μ * ((1 / ‖x‖) * (x p * V₁ p x) - V x / ‖x‖ ^ 3 * x p ^ 2) := fun p => by unfold G₁; ring
  simp only [h, ← mul_sum, sum_sub_distrib, euler, sum_sq]
  unfold G; field_simp; ring

/-- `ΔG = 16√2 r - 32 G/r²`. -/
theorem G_laplace {x : B} (hx : x ≠ 0) : ∑ p, G₂ p x = 32 * μ * ‖x‖ - 32 * G x / ‖x‖ ^ 2 := by
  have hr := norm_ne_zero_iff.mpr hx
  have h : ∀ p, G₂ p x = μ * ((1 / ‖x‖) * V₂ p x - 2 / ‖x‖ ^ 3 * (x p * V₁ p x) - V x / ‖x‖ ^ 3 + 3 * V x / ‖x‖ ^ 5 * x p ^ 2) := fun p => by unfold G₂; ring
  simp only [h, ← mul_sum, sum_sub_distrib, sum_add_distrib, euler, laplace, sum_sq, T_eq, sum_const, card_ι, nsmul_eq_mul]
  unfold G; push_cast; field_simp; ring

def ρ (x : B) : ℝ := 7 / 4 * V x ^ 2 / ‖x‖ ^ 4 - 3 * dt x / ‖x‖ ^ 2

/-- `V - ½|∇G|² = ρ`. -/
theorem G_gradient {x : B} (hx : x ≠ 0) : ∑ p, G₁ p x ^ 2 = 2 * (V x - ρ x) := by
  have hr := norm_ne_zero_iff.mpr hx
  have h : ∀ p, G₁ p x ^ 2 = (μ * μ) * ((1 / ‖x‖ ^ 2) * V₁ p x ^ 2 - 2 * V x / ‖x‖ ^ 4 * (x p * V₁ p x) + V x ^ 2 / ‖x‖ ^ 6 * x p ^ 2) := fun p => by unfold G₁; field_simp; ring
  simp only [h, ← mul_sum, sum_sub_distrib, sum_add_distrib, euler, PotentialCalc.gradient, sum_sq, T_eq, μ_sq]
  unfold ρ; field_simp; ring

theorem ρ_bound {x : B} (hx : x ≠ 0) : 0 ≤ ρ x ∧ ρ x ≤ 7 / 2 * G x ^ 2 / ‖x‖ ^ 2 := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 := dt_le x
  have h2 := dt_nonneg x
  rw [T_eq] at h1
  have e1 : ρ x = (7 / 4 * V x ^ 2 - 3 * ‖x‖ ^ 2 * dt x) / ‖x‖ ^ 4 := by unfold ρ; field_simp
  have e2 : 7 / 2 * G x ^ 2 / ‖x‖ ^ 2 = 7 / 4 * V x ^ 2 / ‖x‖ ^ 4 := by
    have : G x ^ 2 = 1 / 2 * (V x ^ 2 / ‖x‖ ^ 2) := by unfold G; rw [mul_pow, sq μ, μ_sq, div_pow]
    rw [this]; field_simp; ring
  constructor
  · rw [e1]; exact div_nonneg (by nlinarith [sq_nonneg (V x)]) (by positivity)
  · rw [e1, e2]; exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (sq_nonneg ‖x‖) h2]) (by positivity)

/-! ### The scalar factor. -/

variable {c c' c'' : ℝ → ℂ}

def u (c : ℝ → ℂ) (x : B) : ℂ := Real.exp (-G x) • c ‖x‖
def u₁ (c c' : ℝ → ℂ) (p : Fin 9 × Fin 3) (x : B) : ℂ := Real.exp (-G x) • ((x p / ‖x‖) • c' ‖x‖ - G₁ p x • c ‖x‖)
def u₂ (c c' c'' : ℝ → ℂ) (p : Fin 9 × Fin 3) (x : B) : ℂ :=
  Real.exp (-G x) • (((G₁ p x ^ 2 - G₂ p x) • c ‖x‖) - (2 * G₁ p x * (x p / ‖x‖)) • c' ‖x‖ + (1 / ‖x‖ - x p ^ 2 / ‖x‖ ^ 3) • c' ‖x‖ + (x p ^ 2 / ‖x‖ ^ 2) • c'' ‖x‖)

theorem u_D2 (h1 : ∀ r > 0, HasDerivAt c (c' r) r) (h2 : ∀ r > 0, HasDerivAt c' (c'' r) r) : D2 (u c) (u₁ c c') (u₂ c c' c'') := fun p => by
  have hE : D2 (fun x : B => Real.exp (-G x)) _ _ := G_D2.comp (φ := fun g => Real.exp (-g)) (φ' := fun g => -Real.exp (-g)) (φ'' := fun g => Real.exp (-g))
    (fun x _ => by simpa using (hasDerivAt_neg (G x)).exp) (fun x _ => by
      have h := (hasDerivAt_neg (G x)).exp.neg
      convert h using 1; ring)
  have h := (hE.bilin (ContinuousLinearMap.lsmul ℝ ℝ) (radial (ι := Fin 9 × Fin 3) h1 h2)) p
  have e1 : (fun x : B => (ContinuousLinearMap.lsmul ℝ ℝ (G₁ p x • -Real.exp (-G x))) (c ‖x‖) + (ContinuousLinearMap.lsmul ℝ ℝ (Real.exp (-G x))) ((x p / ‖x‖) • c' ‖x‖)) = u₁ c c' p := by
    funext x; unfold u₁; simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]; module
  constructor
  · rw [← e1]; exact h.1
  · rw [← e1]
    refine h.2.congr fun x _ => ?_
    unfold u₂
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    module

/-- **The scalar identity.** -/
theorem scalar_identity (κ : ℝ) {x : B} (hx : x ≠ 0) :
    -(1 / 2 : ℝ) • ∑ p, u₂ c c' c'' p x + (V x - 16 * μ * ‖x‖ - κ) • u c x =
      Real.exp (-G x) • (-(1 / 2 : ℝ) • (c'' ‖x‖ + (2 * κ) • c ‖x‖) + (-(13 / ‖x‖) + 3 * G x / ‖x‖) • c' ‖x‖ + (ρ x - 16 * G x / ‖x‖ ^ 2) • c ‖x‖) := by
  have hr := norm_ne_zero_iff.mpr hx
  have h : ∑ p, u₂ c c' c'' p x = Real.exp (-G x) • (((∑ p, G₁ p x ^ 2) - ∑ p, G₂ p x) • c ‖x‖ - (2 / ‖x‖ * ∑ p, x p * G₁ p x) • c' ‖x‖ + (27 / ‖x‖ - (∑ p, x p ^ 2) / ‖x‖ ^ 3) • c' ‖x‖ + ((∑ p, x p ^ 2) / ‖x‖ ^ 2) • c'' ‖x‖) := by
    have e3 : (27 : ℝ) / ‖x‖ = ∑ _p : Fin 9 × Fin 3, 1 / ‖x‖ := by rw [sum_const, card_ι, nsmul_eq_mul]; push_cast; ring
    rw [e3, sum_div, sum_div, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, sum_smul, sum_smul, sum_smul, sum_smul, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib, smul_sum]
    refine sum_congr rfl fun p _ => ?_
    unfold u₂
    congr 4
    congr 1; ring
  rw [h, G_euler hx, G_gradient hx, G_laplace hx, sum_sq]
  have e4 : ‖x‖ ^ 2 / ‖x‖ ^ 2 = 1 := div_self (pow_ne_zero 2 hr)
  have e5 : ‖x‖ ^ 2 / ‖x‖ ^ 3 = 1 / ‖x‖ := by field_simp
  rw [e4, e5]
  unfold u
  module

#print axioms G_D2
#print axioms ρ_bound
#print axioms u_D2
#print axioms scalar_identity
end
end FCP.PhaseCalc
