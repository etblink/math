import Mathlib

/-! LOCAL CANDIDATE, not qualified. Levels of a sum of commuting operators with equal scalar squares, and the filter on the lowest level.

If `h i` commute and `h i ^ 2 = μ²`, the sum of `n` of them is a root of `∏_{j ≤ n} (t - (2 j - n) μ)`. `filter` is the product over `j ≥ 1`, normalised to be `1` at the lowest level `- n μ`. -/
set_option autoImplicit false

namespace FCP.Levels
noncomputable section
open Polynomial

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- `∏_{j < k} (t - (a + 2 j μ))`. -/
def ladder (μ a : ℝ) (k : ℕ) : ℝ[X] := ∏ j ∈ Finset.range k, (X - C (a + 2 * j * μ))

theorem ladder_succ (μ a : ℝ) (k : ℕ) : ladder μ a (k + 1) = (X - C a) * ladder μ (a + 2 * μ) k := by
  unfold ladder
  rw [Finset.prod_range_succ', mul_comm]
  congr 1
  · push_cast; ring_nf
  · refine Finset.prod_congr rfl fun j _ => ?_
    congr 2; push_cast; ring

theorem ladder_last (μ a : ℝ) (k : ℕ) : ladder μ a (k + 1) = ladder μ a k * (X - C (a + 2 * k * μ)) := Finset.prod_range_succ _ _

/-- On the range of `h + s`, `s = ±μ`, a polynomial in `H + h` is the polynomial in `H + s`. -/
theorem shift {H h : A} {s : ℝ} (hc : Commute H h) (hs : h * h = algebraMap ℝ A (s * s)) (q : ℝ[X]) : (h + algebraMap ℝ A s) * aeval (H + h) q = (h + algebraMap ℝ A s) * aeval (H + algebraMap ℝ A s) q := by
  have h1 : (h + algebraMap ℝ A s) * h = (h + algebraMap ℝ A s) * algebraMap ℝ A s := by
    rw [add_mul, add_mul, hs, ← map_mul, ← Algebra.commutes s h, add_comm]
  have hH : Commute (h + algebraMap ℝ A s) H := hc.symm.add_left (Algebra.commutes s H)
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, mul_add, mul_add, hp, hq]
  | monomial n c =>
    have h2 : ∀ n : ℕ, (h + algebraMap ℝ A s) * (H + h) ^ n = (h + algebraMap ℝ A s) * (H + algebraMap ℝ A s) ^ n := fun n => by
      induction n with
      | zero => rw [pow_zero, pow_zero]
      | succ n ih =>
        have h3 : Commute (H + algebraMap ℝ A s) h := hc.add_left (Algebra.commutes s h)
        have h5 : Commute (h + algebraMap ℝ A s) (H + algebraMap ℝ A s) := hH.add_right (Algebra.commutes s _).symm
        have h6 := (h5.pow_right n).eq
        rw [pow_succ, ← mul_assoc, ih, h6, mul_assoc, mul_add, h1, ← mul_add, ← mul_assoc, ← h6, add_comm H (algebraMap ℝ A s), add_comm (algebraMap ℝ A s) H, mul_assoc, ← pow_succ]
    rw [aeval_monomial, aeval_monomial, ← mul_assoc, ← mul_assoc, ← Algebra.commutes c (h + algebraMap ℝ A s), mul_assoc, mul_assoc, h2]

theorem aeval_shift (H : A) (s : ℝ) (μ a : ℝ) (k : ℕ) : aeval (H + algebraMap ℝ A s) (ladder μ a k) = aeval H (ladder μ (a - s) k) := by
  induction k with
  | zero => simp [ladder]
  | succ k ih =>
    rw [ladder_last, ladder_last, map_mul, map_mul, ih, map_sub, map_sub, aeval_X, aeval_X, aeval_C, aeval_C, show a - s + 2 * k * μ = a + 2 * k * μ - s by ring, map_sub]
    congr 1; abel

/-- One more commuting operator adds one level. -/
theorem step {H h : A} {μ : ℝ} (hμ : μ ≠ 0) (hc : Commute H h) (hs : h * h = algebraMap ℝ A (μ * μ)) {a : ℝ} {k : ℕ} (h0 : aeval H (ladder μ a k) = 0) : aeval (H + h) (ladder μ (a - μ) (k + 1)) = 0 := by
  have h1 : (h + algebraMap ℝ A μ) * aeval (H + h) (ladder μ (a - μ) (k + 1)) = 0 := by
    rw [shift hc hs, aeval_shift, ladder_succ, map_mul, show a - μ - μ + 2 * μ = a by ring, h0, mul_zero, mul_zero]
  have h2 : (h + algebraMap ℝ A (-μ)) * aeval (H + h) (ladder μ (a - μ) (k + 1)) = 0 := by
    rw [shift hc (by rw [hs]; congr 1; ring), aeval_shift, ladder_last, map_mul, show a - μ - -μ = a by ring, h0, zero_mul, mul_zero]
  have h3 : algebraMap ℝ A (2 * μ) * aeval (H + h) (ladder μ (a - μ) (k + 1)) = 0 := by
    have : algebraMap ℝ A (2 * μ) = (h + algebraMap ℝ A μ) - (h + algebraMap ℝ A (-μ)) := by rw [two_mul, map_add, map_neg]; abel
    rw [this, sub_mul, h1, h2, sub_zero]
  have h4 := congrArg (fun z => algebraMap ℝ A ((2 * μ)⁻¹) * z) h3
  simp only [← mul_assoc, ← map_mul, mul_zero] at h4
  rwa [mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hμ), map_one, one_mul] at h4

/-- **Levels.** -/
theorem levels {μ : ℝ} (hμ : μ ≠ 0) (n : ℕ) (h : ℕ → A) (hc : ∀ i j, Commute (h i) (h j)) (hs : ∀ i < n, h i * h i = algebraMap ℝ A (μ * μ)) : aeval (∑ i ∈ Finset.range n, h i) (ladder μ (-(n * μ)) (n + 1)) = 0 := by
  induction n with
  | zero => simp [ladder]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := step hμ (Commute.sum_left _ _ _ fun i _ => hc i n) (hs n (Nat.lt_succ_self n)) (ih fun i hi => hs i (hi.trans (Nat.lt_succ_self n)))
    rwa [show -((n : ℝ) * μ) - μ = -((n + 1 : ℕ) * μ) by push_cast; ring] at h1

/-- The filter on the lowest level. -/
def filter (μ : ℝ) (n : ℕ) : ℝ[X] := C (∏ j ∈ Finset.range n, (-(2 * (j + 1 : ℝ) * μ)))⁻¹ * ladder μ (-(n * μ) + 2 * μ) n

/-- The filter maps into the lowest level. -/
theorem filter_lowest {μ : ℝ} {n : ℕ} {T : A} (h : aeval T (ladder μ (-(n * μ)) (n + 1)) = 0) : (T - algebraMap ℝ A (-(n * μ))) * aeval T (filter μ n) = 0 := by
  unfold filter
  rw [ladder_succ, map_mul, map_sub, aeval_X, aeval_C] at h
  rw [map_mul, aeval_C, ← mul_assoc, ← Algebra.commutes, mul_assoc, h, mul_zero]

/-- The filter is `1` at the lowest level. -/
theorem filter_eval {μ : ℝ} (hμ : μ ≠ 0) (n : ℕ) : (filter μ n).eval (-(n * μ)) = 1 := by
  unfold filter ladder
  rw [eval_mul, eval_C, eval_prod]
  have : ∀ j ∈ Finset.range n, (X - C (-(n * μ) + 2 * μ + 2 * (j : ℝ) * μ)).eval (-(n * μ)) = -(2 * (j + 1 : ℝ) * μ) := fun j _ => by
    rw [eval_sub, eval_X, eval_C]; ring
  rw [Finset.prod_congr rfl this]
  exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun j _ => neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero (by positivity)) hμ))

#print axioms levels
#print axioms filter_lowest
#print axioms filter_eval
end
end FCP.Levels
