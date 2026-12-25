import Levels

/-! LOCAL CANDIDATE, not qualified. The filter near an operator with exact levels, with explicit constants.

If `T₀` has the levels exactly and `T` is at distance `δ` from it, then `(T + n μ) · filter(T)` has norm at most `N (n+1) b^n δ`, where `b` bounds the factors and `N = ∏ (2 j μ)⁻¹`. The filter itself moves by at most `N n b^(n-1) δ`. -/
set_option autoImplicit false

namespace FCP.Levels
noncomputable section
open Polynomial

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A]

theorem ladder_norm {μ a b : ℝ} {T : A} (k : ℕ) (hb : ∀ j < k, ‖T - algebraMap ℝ A (a + 2 * j * μ)‖ ≤ b) : ‖aeval T (ladder μ a k)‖ ≤ b ^ k := by
  induction k with
  | zero => simp [ladder]
  | succ k ih =>
    rw [ladder_last, map_mul, map_sub, aeval_X, aeval_C, pow_succ]
    have h1 := hb k (Nat.lt_succ_self k)
    have h2 := ih fun j hj => hb j (hj.trans (Nat.lt_succ_self k))
    exact (norm_mul_le _ _).trans (mul_le_mul h2 h1 (norm_nonneg _) ((norm_nonneg _).trans h2))

/-- **Explicit Lipschitz bound** for the product of the factors. -/
theorem ladder_lipschitz {μ a b : ℝ} (hb0 : 0 ≤ b) {T T₀ : A} (k : ℕ) (hb : ∀ j < k, ‖T - algebraMap ℝ A (a + 2 * j * μ)‖ ≤ b) (hb' : ∀ j < k, ‖T₀ - algebraMap ℝ A (a + 2 * j * μ)‖ ≤ b) :
    ‖aeval T (ladder μ a k) - aeval T₀ (ladder μ a k)‖ ≤ k * b ^ (k - 1) * ‖T - T₀‖ := by
  induction k with
  | zero => simp [ladder]
  | succ k ih =>
    have h1 := ih (fun j hj => hb j (hj.trans (Nat.lt_succ_self k))) fun j hj => hb' j (hj.trans (Nat.lt_succ_self k))
    have h2 := ladder_norm k fun j hj => hb j (hj.trans (Nat.lt_succ_self k))
    have h3 := hb' k (Nat.lt_succ_self k)
    rw [ladder_last, map_mul, map_mul, map_sub, map_sub, aeval_X, aeval_X, aeval_C, aeval_C]
    set P := aeval T (ladder μ a k)
    set P₀ := aeval T₀ (ladder μ a k)
    set e := algebraMap ℝ A (a + 2 * k * μ)
    have e1 : P * (T - e) - P₀ * (T₀ - e) = P * (T - T₀) + (P - P₀) * (T₀ - e) := by noncomm_ring
    rw [e1, Nat.add_sub_cancel]
    have h4 : ‖P * (T - T₀)‖ ≤ b ^ k * ‖T - T₀‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have h5 : ‖(P - P₀) * (T₀ - e)‖ ≤ k * b ^ (k - 1) * ‖T - T₀‖ * b := (norm_mul_le _ _).trans (mul_le_mul h1 h3 (norm_nonneg _) (by positivity))
    have h6 : (k : ℝ) * b ^ (k - 1) * ‖T - T₀‖ * b = k * b ^ k * ‖T - T₀‖ := by
      rcases k with _ | k
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]; ring
    rw [h6] at h5
    refine (norm_add_le _ _).trans ((add_le_add h4 h5).trans (le_of_eq ?_))
    push_cast; ring

/-- The normalisation of the filter. -/
def normal (μ : ℝ) (n : ℕ) : ℝ := |(∏ j ∈ Finset.range n, (-(2 * (j + 1 : ℝ) * μ)))⁻¹|

theorem factor_le {μ b : ℝ} (hμ : 0 ≤ μ) {T : A} {n : ℕ} (hT : ‖T‖ + n * μ ≤ b) {j : ℕ} (hj : j ≤ n) : ‖T - algebraMap ℝ A (-(n * μ) + 2 * j * μ)‖ ≤ b := by
  refine (norm_sub_le _ _).trans (le_trans (add_le_add_right ?_ _) hT)
  rw [norm_algebraMap', Real.norm_eq_abs, abs_le]
  have h1 : (j : ℝ) ≤ n := by exact_mod_cast hj
  have h2 : (j : ℝ) * μ ≤ n * μ := mul_le_mul_of_nonneg_right h1 hμ
  have h3 : 0 ≤ (j : ℝ) * μ := by positivity
  constructor <;> nlinarith

/-- **The defect of the filter.** -/
theorem filter_defect {μ b : ℝ} (hμ : 0 ≤ μ) {n : ℕ} {T T₀ : A} (hT : ‖T‖ + n * μ ≤ b) (hT₀ : ‖T₀‖ + n * μ ≤ b) (h0 : aeval T₀ (ladder μ (-(n * μ)) (n + 1)) = 0) :
    ‖(T - algebraMap ℝ A (-(n * μ))) * aeval T (filter μ n)‖ ≤ normal μ n * ((n + 1) * b ^ n * ‖T - T₀‖) := by
  have hb0 : 0 ≤ b := le_trans (by positivity) hT
  have e1 : (T - algebraMap ℝ A (-(n * μ))) * aeval T (filter μ n) = (∏ j ∈ Finset.range n, (-(2 * (j + 1 : ℝ) * μ)))⁻¹ • aeval T (ladder μ (-(n * μ)) (n + 1)) := by
    unfold filter
    rw [ladder_succ, map_mul, map_mul, map_sub, aeval_X, aeval_C, aeval_C, ← mul_assoc, ← Algebra.commutes, mul_assoc, Algebra.smul_def]
  rw [e1, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 := ladder_lipschitz (μ := μ) (a := -(n * μ)) hb0 (n + 1) (fun j hj => factor_le hμ hT (Nat.lt_succ_iff.mp hj)) fun j hj => factor_le hμ hT₀ (Nat.lt_succ_iff.mp hj)
  rw [h0, sub_zero, Nat.add_sub_cancel] at h1
  push_cast at h1; exact h1

/-- The filter is Lipschitz. -/
theorem filter_lipschitz {μ b : ℝ} (hμ : 0 ≤ μ) {n : ℕ} {T T₀ : A} (hT : ‖T‖ + n * μ ≤ b) (hT₀ : ‖T₀‖ + n * μ ≤ b) :
    ‖aeval T (filter μ n) - aeval T₀ (filter μ n)‖ ≤ normal μ n * (n * b ^ (n - 1) * ‖T - T₀‖) := by
  have hb0 : 0 ≤ b := le_trans (by positivity) hT
  unfold filter
  rw [map_mul, map_mul, aeval_C, aeval_C, ← mul_sub]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_algebraMap', Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have e : ∀ j : ℕ, -(n * μ) + 2 * μ + 2 * (j : ℝ) * μ = -(n * μ) + 2 * ((j + 1 : ℕ) : ℝ) * μ := fun j => by push_cast; ring
  exact ladder_lipschitz hb0 n (fun j hj => by rw [e]; exact factor_le hμ hT hj) fun j hj => by rw [e]; exact factor_le hμ hT₀ hj

#print axioms ladder_lipschitz
#print axioms filter_defect
#print axioms filter_lipschitz
end
end FCP.Levels
