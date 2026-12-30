import Mathlib

/-! LOCAL CANDIDATE, not qualified. **Cauchy–Schwarz after an orthogonal partition of a finite index**, and the scalar step of the regulated Hardy estimate. No physics.

For symmetric idempotent real matrices `P g` with sum `1`, `Σ_α ⟪u α, v α⟫ = Σ_g Σ_α ⟪(P g u) α, (P g v) α⟫`, so the pairing is at most `Σ_g ‖P g u‖ ‖P g v‖`. -/
set_option autoImplicit false

namespace FCP.GroupedPairing
noncomputable section
open Finset

section Mix
variable {ι κ E F : Type*} [Fintype ι]

/-- A real matrix acting on the index of a family. -/
def mix [AddCommMonoid E] [Module ℂ E] (p : Matrix ι ι ℝ) (u : ι → E) (a : ι) : E := ∑ b, (p a b : ℂ) • u b

theorem mix_map [AddCommMonoid E] [Module ℂ E] [AddCommMonoid F] [Module ℂ F] (L : E →ₗ[ℂ] F) (p : Matrix ι ι ℝ) (u : ι → E) (a : ι) : L (mix p u a) = mix p (fun b => L (u b)) a := by
  unfold mix; rw [map_sum]; exact sum_congr rfl fun b _ => map_smul L _ _

variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The partition of the index does not change the pairing. -/
theorem split [DecidableEq ι] [Fintype κ] (P : κ → Matrix ι ι ℝ) (hs : ∀ g, (P g).transpose = P g) (hi : ∀ g, P g * P g = P g) (h1 : ∑ g, P g = 1) (u v : ι → E) :
    ∑ a, inner ℂ (u a) (v a) = ∑ g, ∑ a, inner ℂ (mix (P g) u a) (mix (P g) v a) := by
  have e1 : ∀ g, ∑ a, inner ℂ (mix (P g) u a) (mix (P g) v a) = ∑ b, ∑ c, (P g b c : ℂ) * inner ℂ (u b) (v c) := fun g => by
    have e2 : ∀ a, inner ℂ (mix (P g) u a) (mix (P g) v a) = ∑ b, ∑ c, ((P g b a * P g a c : ℝ) : ℂ) * inner ℂ (u b) (v c) := fun a => by
      unfold mix
      rw [sum_inner]
      refine sum_congr rfl fun b _ => ?_
      rw [inner_smul_left, inner_sum, mul_sum, Complex.conj_ofReal]
      refine sum_congr rfl fun c _ => ?_
      rw [inner_smul_right, show P g a b = P g b a from congrFun (congrFun (hs g) b) a]; push_cast; ring
    simp_rw [e2]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_mul, ← Complex.ofReal_sum, ← Matrix.mul_apply, hi g]
  simp_rw [e1]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  have e3 : ∀ c, ∑ g, (P g b c : ℂ) * inner ℂ (u b) (v c) = if b = c then inner ℂ (u b) (v c) else 0 := fun c => by
    rw [← sum_mul, ← Complex.ofReal_sum, ← Matrix.sum_apply, h1, Matrix.one_apply]; split_ifs <;> simp
  simp_rw [e3]; simp

/-- **Grouped Cauchy–Schwarz.** -/
theorem pairing_le [DecidableEq ι] [Fintype κ] (P : κ → Matrix ι ι ℝ) (hs : ∀ g, (P g).transpose = P g) (hi : ∀ g, P g * P g = P g) (h1 : ∑ g, P g = 1) (u v : ι → E) (A B : κ → ℝ)
    (hu : ∀ g, ∑ a, ‖mix (P g) u a‖ ^ 2 ≤ A g) (hv : ∀ g, ∑ a, ‖mix (P g) v a‖ ^ 2 ≤ B g) : ‖∑ a, inner ℂ (u a) (v a)‖ ≤ ∑ g, √(A g) * √(B g) := by
  rw [split P hs hi h1]
  refine (norm_sum_le _ _).trans (sum_le_sum fun g _ => ?_)
  refine ((norm_sum_le _ _).trans (sum_le_sum fun a _ => norm_inner_le_norm _ _)).trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
  exact mul_le_mul (Real.sqrt_le_sqrt (hu g)) (Real.sqrt_le_sqrt (hv g)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
end Mix

/-- A quadratic form with a diagonal Gram matrix. -/
theorem quad_diag {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (F : κ → ι → ℝ) (a : κ → ℝ) (h : ∀ k l, ∑ i, F k i * F l i = if k = l then a k else 0) (y : κ → ℝ) : ∑ i, (∑ k, y k * F k i) ^ 2 = ∑ k, a k * y k ^ 2 := by
  have e : ∀ i, (∑ k, y k * F k i) ^ 2 = ∑ k, ∑ l, y k * y l * (F k i * F l i) := fun i => by
    rw [pow_two, sum_mul_sum]; exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, h, mul_ite, mul_zero]
  rw [sum_ite_eq, ite_eq_left (mem_univ k)]; ring

/-! ### The scalar step. -/

/-- `Σ_g √(d_g q_g)` for `(d, q) = (6, 27/1568), (8, 1/56), (2, 1/1568)`. -/
def S : ℝ := 5 / 14 + √(1 / 7)

/-- The constant of the grouped estimate. -/
def C : ℝ := (2 * S / (2 - √2 * S)) ^ 2

theorem S_pos : 0 < S := by unfold S; positivity
theorem S_lt : S < 7352 / 10000 := by
  have h : √(1 / 7 : ℝ) < 7352 / 10000 - 5 / 14 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold S; linarith
theorem r_lt : √(2 : ℝ) < 14143 / 10000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
theorem den_pos : 24 / 25 < 2 - √2 * S := by
  have h : √2 * S < 14143 / 10000 * (7352 / 10000) := mul_lt_mul'' r_lt S_lt (Real.sqrt_nonneg _) S_pos.le
  linarith [show (14143 / 10000 * (7352 / 10000) : ℝ) < 26 / 25 by norm_num]

theorem C_nonneg : 0 ≤ C := sq_nonneg _

/-- **The rational bound.** -/
theorem C_lt : C < 47 / 20 := by
  have h0 := den_pos
  have h1 : 2 * S / (2 - √2 * S) < 2 * (7352 / 10000) / (24 / 25) := by
    refine div_lt_div₀ (by linarith [S_lt]) h0.le (by norm_num) (by norm_num)
  have h2 : 0 ≤ 2 * S / (2 - √2 * S) := div_nonneg (by linarith [S_pos]) (by linarith)
  unfold C
  calc (2 * S / (2 - √2 * S)) ^ 2 < (2 * (7352 / 10000) / (24 / 25)) ^ 2 := pow_lt_pow_left₀ h1 h2 (by norm_num)
    _ < 47 / 20 := by norm_num

/-- `2a ≤ 2S√(ea) + √2 S a` gives `a ≤ C e`. -/
theorem absorb {a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (h : 2 * a ≤ 2 * S * √(e * a) + √2 * S * a) : a ≤ C * e := by
  have h0 : 0 < 2 - √2 * S := lt_trans (by norm_num) den_pos
  rcases ha.eq_or_lt with rfl | ha'
  · exact mul_nonneg C_nonneg he
  have h1 : a ≤ 2 * S / (2 - √2 * S) * √(e * a) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h0]; linarith
  have h2 := pow_le_pow_left₀ ha h1 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg he ha)] at h2
  exact le_of_mul_le_mul_right (by calc a * a = a ^ 2 := by ring
    _ ≤ C * (e * a) := h2
    _ = C * e * a := by ring) ha'

#print axioms split
#print axioms pairing_le
#print axioms quad_diag
#print axioms C_lt
#print axioms absorb
end
end FCP.GroupedPairing
