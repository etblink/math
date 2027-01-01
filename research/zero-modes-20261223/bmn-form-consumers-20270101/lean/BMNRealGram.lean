import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reusable real Gram consumer. No project operators are assumed. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BMNOdd
open scoped BigOperators
open Complex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem norm_sum_sq_of_re_orth {ι : Type*} (s : Finset ι) (v : ι → E)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (inner ℂ (v a) (v b)).re = 0) :
    ‖∑ a ∈ s, v a‖ ^ 2 = ∑ a ∈ s, ‖v a‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq (𝕜 := ℂ)]
    have hcross : (inner ℂ (v a) (∑ b ∈ s, v b)).re = 0 := by
      rw [inner_sum]
      change Complex.reCLM (∑ b ∈ s, inner ℂ (v a) (v b)) = 0
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro b hb
      exact h a (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb)
        (fun hab => ha (hab ▸ hb))
    change ‖v a‖ ^ 2 + 2 * (inner ℂ (v a) (∑ b ∈ s, v b)).re +
      ‖∑ b ∈ s, v b‖ ^ 2 = _
    rw [hcross, ih (fun b hb c hc hbc =>
      h b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hbc)]
    ring

theorem real_cross_zero (x y : E)
    (h : inner ℂ x y + inner ℂ y x = 0) :
    (inner ℂ x y).re = 0 := by
  have hr := congrArg Complex.re h
  have hs : (inner ℂ x y).re = (inner ℂ y x).re := inner_re_symm (𝕜 := ℂ) x y
  simp only [Complex.add_re, Complex.zero_re] at hr
  linarith only [hr, hs]

/-- The mixed condition is the symmetrized complex pairing, not the vanishing
of the complex inner product. Real polarization coefficients are essential. -/
theorem unit_real_combination {ι : Type*} [Fintype ι] (v : ι → E) (w : ι → ℝ) (q : ℝ)
    (hw : ∑ a, w a ^ 2 = 1) (hd : ∀ a, ‖v a‖ ^ 2 = q)
    (ha : ∀ a b, a ≠ b → inner ℂ (v a) (v b) + inner ℂ (v b) (v a) = 0) :
    ‖∑ a, (w a : ℂ) • v a‖ ^ 2 = q := by
  classical
  rw [norm_sum_sq_of_re_orth]
  · calc
      _ = ∑ a, w a ^ 2 * q := by
        apply Finset.sum_congr rfl
        intro a _
        rw [norm_smul, mul_pow, hd a, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ = q := by rw [← Finset.sum_mul, hw, one_mul]
  · intro a _ b _ hab
    rw [inner_smul_left, inner_smul_right]
    simp [Complex.mul_re, real_cross_zero _ _ (ha a b hab)]

/-- Uniform scaling preserves the real Gram contract with the energy scaled
by the square. The literal dilation transport is a separate obligation. -/
theorem scaled_gram {ι : Type*} (v : ι → E) (s q : ℝ)
    (hd : ∀ a, ‖v a‖ ^ 2 = q)
    (ha : ∀ a b, a ≠ b → inner ℂ (v a) (v b) + inner ℂ (v b) (v a) = 0) :
    (∀ a, ‖(s : ℂ) • v a‖ ^ 2 = s ^ 2 * q) ∧
      ∀ a b, a ≠ b →
        inner ℂ ((s : ℂ) • v a) ((s : ℂ) • v b) +
        inner ℂ ((s : ℂ) • v b) ((s : ℂ) • v a) = 0 := by
  constructor
  · intro a
    rw [norm_smul, mul_pow, hd a, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · intro a b hab
    simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [← mul_add, ← mul_add, ha a b hab, mul_zero, mul_zero]

end FCP.BMNOdd
#print axioms FCP.BMNOdd.norm_sum_sq_of_re_orth
#print axioms FCP.BMNOdd.real_cross_zero
#print axioms FCP.BMNOdd.unit_real_combination
#print axioms FCP.BMNOdd.scaled_gram
