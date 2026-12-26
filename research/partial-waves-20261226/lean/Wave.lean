import Mathlib

/-! LOCAL CANDIDATE, not qualified. Obligation W3, the part in coordinates. Mathlib only.

`p a b x = Σ_A (x_{aA} + i x_{bA})²` for a real 9×3 matrix `x`. Bounds for `p`, for its derivative, and from below: for some pair of different rows `|x|⁴ ≤ 81 |p a b x|²`. The last one uses that `x xᵀ` has rank at most 3. -/
set_option autoImplicit false

namespace FCP.Wave
noncomputable section
open Finset
local notation "B" => EuclideanSpace ℝ (Fin 9 × Fin 3)

/-- Entry `A` of `x_a + i x_b`. -/
def w (a b : Fin 9) (x : B) (A : Fin 3) : ℂ := (x (a, A) : ℂ) + Complex.I * (x (b, A) : ℂ)

/-- **The quadratic form.** -/
def p (a b : Fin 9) (x : B) : ℂ := ∑ A, w a b x A ^ 2

theorem w_sq (a b : Fin 9) (x : B) (A : Fin 3) : ‖w a b x A‖ ^ 2 = x (a, A) ^ 2 + x (b, A) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [w]; ring

theorem norm_sq (x : B) : ‖x‖ ^ 2 = ∑ i, ∑ A, x (i, A) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]

theorem two_rows {a b : Fin 9} (h : a ≠ b) (g : Fin 9 → ℝ) (hg : ∀ i, 0 ≤ g i) : g a + g b ≤ ∑ i, g i := by
  rw [← Finset.sum_pair h]; exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hg i

theorem p_le {a b : Fin 9} (h : a ≠ b) (x : B) : ‖p a b x‖ ≤ ‖x‖ ^ 2 := by
  calc _ ≤ ∑ A, ‖w a b x A ^ 2‖ := norm_sum_le _ _
    _ = ∑ A, x (a, A) ^ 2 + ∑ A, x (b, A) ^ 2 := by rw [← sum_add_distrib]; exact sum_congr rfl fun A _ => by rw [norm_pow, w_sq]
    _ ≤ _ := by rw [norm_sq]; exact two_rows h (fun i => ∑ A, x (i, A) ^ 2) fun i => sum_nonneg fun A _ => sq_nonneg _

theorem w_le {a b : Fin 9} (h : a ≠ b) (x : B) (A : Fin 3) : ‖w a b x A‖ ≤ ‖x‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [w_sq, norm_sq]
  refine (two_rows h (fun i => x (i, A) ^ 2) fun i => sq_nonneg _).trans (sum_le_sum fun i _ => ?_)
  exact single_le_sum (f := fun A => x (i, A) ^ 2) (fun A _ => sq_nonneg _) (mem_univ A)

/-! ### Derivatives. -/

/-- `w` as a linear map. -/
def wL (a b : Fin 9) (A : Fin 3) : B →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (a, A)) + (Complex.I • Complex.ofRealCLM).comp (EuclideanSpace.proj (b, A))

theorem wL_apply (a b : Fin 9) (A : Fin 3) (x : B) : wL a b A x = w a b x A := by simp [wL, w]

theorem p_eq (a b : Fin 9) : p a b = fun x => ∑ A, wL a b A x ^ 2 := by funext x; simp only [wL_apply]; rfl

theorem p_smooth (a b : Fin 9) : ContDiff ℝ (⊤ : ℕ∞) (p a b) := by
  rw [p_eq]; exact ContDiff.sum fun A _ => ((wL a b A).contDiff).pow 2

/-- The function: a power of `p`. -/
def h (a b : Fin 9) (m : ℕ) (x : B) : ℂ := p a b x ^ m

theorem h_smooth (a b : Fin 9) (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (h a b m) := (p_smooth a b).pow m

theorem p_deriv (a b : Fin 9) (x v : B) : fderiv ℝ (p a b) x v = ∑ A, 2 * w a b x A * w a b v A := by
  have h1 : HasFDerivAt (p a b) (∑ A, (2 * wL a b A x) • wL a b A) x := by
    rw [p_eq]
    refine HasFDerivAt.fun_sum fun A _ => ?_
    have := (wL a b A).hasFDerivAt (x := x) |>.pow 2
    convert this using 1
    norm_num
  rw [h1.fderiv]
  simp [wL_apply]

theorem p_deriv_le {a b : Fin 9} (hab : a ≠ b) (x : B) (q : Fin 9 × Fin 3) : ‖fderiv ℝ (p a b) x (EuclideanSpace.single q 1)‖ ≤ 2 * ‖x‖ := by
  obtain ⟨i, C⟩ := q
  rw [p_deriv]
  have h1 : ∀ A, w a b (EuclideanSpace.single (i, C) (1 : ℝ)) A = if A = C then w a b (EuclideanSpace.single (i, C) (1 : ℝ)) C else 0 := fun A => by
    split_ifs with hA
    · rw [hA]
    · simp [w, hA]
  rw [sum_congr rfl fun A _ => by rw [h1 A]]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  have h2 := w_le hab (EuclideanSpace.single (i, C) (1 : ℝ)) C
  rw [PiLp.norm_single, norm_one] at h2
  rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have := w_le hab x C
  nlinarith [norm_nonneg (w a b x C), norm_nonneg (w a b (EuclideanSpace.single (i, C) (1 : ℝ)) C), norm_nonneg x]

theorem h_le {a b : Fin 9} (hab : a ≠ b) (m : ℕ) {x : B} {R : ℝ} (hx : ‖x‖ ≤ R) : ‖h a b m x‖ ≤ (R ^ 2) ^ m := by
  unfold h; rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((p_le hab x).trans (pow_le_pow_left₀ (norm_nonneg _) hx 2)) m

/-- The derivative is smaller by one power of the distance. -/
theorem h_deriv_le {a b : Fin 9} (hab : a ≠ b) (m : ℕ) {x : B} {R : ℝ} (hR : 0 < R) (hx : ‖x‖ ≤ R) (q : Fin 9 × Fin 3) : ‖fderiv ℝ (h a b m) x (EuclideanSpace.single q 1)‖ ≤ 2 * m * (R ^ 2) ^ m / R := by
  have h1 : fderiv ℝ (h a b m) x (EuclideanSpace.single q 1) = (m * p a b x ^ (m - 1)) * fderiv ℝ (p a b) x (EuclideanSpace.single q 1) := by
    have := ((p_smooth a b).differentiable (by simp)).differentiableAt (x := x) |>.hasFDerivAt.pow m
    unfold h; rw [this.fderiv]; simp
  rw [h1, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  rcases m with _ | m
  · simp
  · have h2 := pow_le_pow_left₀ (norm_nonneg _) ((p_le hab x).trans (pow_le_pow_left₀ (norm_nonneg _) hx 2)) m
    have h3 := (p_deriv_le hab x q).trans (by linarith : 2 * ‖x‖ ≤ 2 * R)
    rw [Nat.add_sub_cancel]
    calc _ ≤ (((m + 1 : ℕ) : ℝ) * (R ^ 2) ^ m) * (2 * R) := by gcongr
      _ = _ := by rw [pow_succ (R ^ 2) m]; field_simp

/-! ### The lower bound. -/

def S (x : B) (i j : Fin 9) : ℝ := ∑ A, x (i, A) * x (j, A)

theorem p_sq (a b : Fin 9) (x : B) : ‖p a b x‖ ^ 2 = (S x a a - S x b b) ^ 2 + 4 * S x a b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h1 : (p a b x).re = S x a a - S x b b := by
    unfold p S w; simp only [Fin.sum_univ_three, sq, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have h2 : (p a b x).im = 2 * S x a b := by
    unfold p S w; simp only [Fin.sum_univ_three, sq, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [h1, h2]; ring

/-- `x xᵀ` has rank at most 3. -/
theorem rank_three (x : B) : (∑ i, S x i i) ^ 2 ≤ 3 * ∑ i, ∑ j, S x i j ^ 2 := by
  have h1 : ∑ i, ∑ j, S x i j ^ 2 = ∑ A, ∑ C, (∑ i, x (i, A) * x (i, C)) ^ 2 := by
    calc _ = ∑ i, ∑ j, ∑ A, ∑ C, x (i, A) * x (j, A) * (x (i, C) * x (j, C)) := sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [S, sq, sum_mul_sum]
      _ = ∑ A, ∑ C, ∑ i, ∑ j, x (i, A) * x (j, A) * (x (i, C) * x (j, C)) := by
        rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
        refine sum_congr rfl fun A _ => ?_
        rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
      _ = _ := sum_congr rfl fun A _ => sum_congr rfl fun C _ => by
        rw [sq, sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, S x i i = ∑ A, ∑ i, x (i, A) * x (i, A) := by unfold S; exact sum_comm
  rw [h1, h2]
  have h3 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 3))) (f := fun A => ∑ i, x (i, A) * x (i, A))
  simp only [card_univ, Fintype.card_fin] at h3
  refine h3.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun A _ => ?_) (by norm_num))
  exact single_le_sum (f := fun C => (∑ i, x (i, A) * x (i, C)) ^ 2) (fun C _ => sq_nonneg _) (mem_univ A)

/-- **For some pair of rows the form is not small.** -/
theorem exists_pair (x : B) : ∃ q : Fin 9 × Fin 9, q.1 ≠ q.2 ∧ ‖x‖ ^ 4 ≤ 81 * ‖p q.1 q.2 x‖ ^ 2 := by
  set T := ∑ i, S x i i with hT
  have hx : ‖x‖ ^ 2 = T := by rw [norm_sq, hT]; exact sum_congr rfl fun i _ => sum_congr rfl fun A _ => sq _
  have hx4 : ‖x‖ ^ 4 = T ^ 2 := by rw [← hx]; ring
  by_contra hc
  push Not at hc
  set D := ∑ i, S x i i ^ 2 with hD
  have h1 : T ^ 2 ≤ 9 * D := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 9))) (f := fun i => S x i i)
    simpa using this
  have h2 := rank_three x
  -- the sum over all ordered pairs
  have h3 : ∑ a, ∑ b, ((S x a a - S x b b) ^ 2 + 4 * S x a b ^ 2) = 18 * D - 2 * T ^ 2 + 4 * ∑ a, ∑ b, S x a b ^ 2 := by
    have e : ∀ a b, (S x a a - S x b b) ^ 2 + 4 * S x a b ^ 2 = S x a a ^ 2 + S x b b ^ 2 - 2 * (S x a a * S x b b) + 4 * S x a b ^ 2 := fun a b => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← sum_mul, ← hD, ← hT]; push_cast; ring
  have h4 : ∀ a b, (S x a a - S x b b) ^ 2 + 4 * S x a b ^ 2 ≤ (if a = b then 4 * S x a a ^ 2 else 0) + (if a = b then 0 else T ^ 2 / 81) := fun a b => by
    by_cases hab : a = b
    · subst hab; simp
    · have := hc (a, b) hab
      rw [hx4, p_sq] at this
      simp only [ite_eq_right hab]; linarith
  have h5 : ∑ a, ∑ b, ((S x a a - S x b b) ^ 2 + 4 * S x a b ^ 2) < 4 * D + 72 * (T ^ 2 / 81) := by
    have h6 : ∑ a : Fin 9, ∑ b : Fin 9, ((if a = b then 4 * S x a a ^ 2 else 0) + (if a = b then 0 else T ^ 2 / 81)) = 4 * D + 72 * (T ^ 2 / 81) := by
      simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum]
      congr 1
      have : ∀ a : Fin 9, ∑ b : Fin 9, (if a = b then 0 else T ^ 2 / 81) = 8 * (T ^ 2 / 81) := fun a => by
        have e : ∀ b : Fin 9, (if a = b then 0 else T ^ 2 / 81) = T ^ 2 / 81 - if a = b then T ^ 2 / 81 else 0 := fun b => by split_ifs <;> ring
        simp only [e, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    rw [← h6]
    refine sum_lt_sum (fun a _ => sum_le_sum fun b _ => h4 a b) ⟨0, mem_univ _, sum_lt_sum (fun b _ => h4 0 b) ⟨1, mem_univ _, ?_⟩⟩
    have := hc (0, 1) (by decide)
    rw [hx4, p_sq] at this
    simp only [show ¬ ((0 : Fin 9) = 1) by decide, ite_false]; linarith
  rw [h3] at h5
  linarith

theorem sum_lower (m : ℕ) (x : B) : (‖x‖ ^ 4 / 81) ^ m ≤ ∑ q ∈ (univ : Finset (Fin 9 × Fin 9)).filter (fun q => q.1 ≠ q.2), ‖h q.1 q.2 m x‖ ^ 2 := by
  obtain ⟨q, hq, hx⟩ := exists_pair x
  have h1 : (‖x‖ ^ 4 / 81) ^ m ≤ ‖h q.1 q.2 m x‖ ^ 2 := by
    unfold h; rw [norm_pow, ← pow_mul, mul_comm m 2, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ (by norm_num)]; linarith) m
  exact h1.trans (single_le_sum (f := fun q : Fin 9 × Fin 9 => ‖h q.1 q.2 m x‖ ^ 2) (fun q _ => sq_nonneg _) (mem_filter.mpr ⟨mem_univ _, hq⟩))

#print axioms h_deriv_le
#print axioms exists_pair
#print axioms sum_lower
end
end FCP.Wave
