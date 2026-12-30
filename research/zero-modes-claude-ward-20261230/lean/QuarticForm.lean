import DiagonalForm
import ParitySplit
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52PolynomialCores

/-! LOCAL CANDIDATE, not qualified. Invariant quartic forms `‖H(x) H(x) v‖²` in terms of the literal scalars `s` and `u`.

`H x = Σ_p x_p K_p` for any 27 linear maps `K_p`. If `f x = ‖H x (H x v)‖²` is invariant under the plane
rotations of rows and columns, then `f = α s² + β u` with `s = invariantS`, `u = invariantU`
(`quartic_form`). On diagonal points, half turns remove the odd powers and quarter turns make the
coefficients symmetric; `DiagonalForm.diagonal` reduces every point to a diagonal one. -/

set_option linter.unusedSectionVars false

namespace FCP.QuarticForm
noncomputable section
open Finset FCP.DiagonalForm FCP.ReducedTrial
open private gram in FCP.BFSSFixed52.invariantU

/-- The literal scalar `u`. -/
def uu (x : Pt) : ℝ := FCP.BFSSFixed52.invariantU fun i a => x (i, a)

def dot (p q : Fin 9 → ℝ) : ℝ := ∑ i, p i * q i
theorem dot_comm (p q) : dot p q = dot q p := sum_congr rfl fun _ _ => mul_comm _ _
def cl (x : Pt) (a : Fin 3) : Fin 9 → ℝ := fun i => x (i, a)

theorem uu_eq (x : Pt) : uu x = (dot (cl x 0) (cl x 0) * dot (cl x 1) (cl x 1) - dot (cl x 0) (cl x 1) ^ 2) +
    (dot (cl x 0) (cl x 0) * dot (cl x 2) (cl x 2) - dot (cl x 0) (cl x 2) ^ 2) +
    (dot (cl x 1) (cl x 1) * dot (cl x 2) (cl x 2) - dot (cl x 1) (cl x 2) ^ 2) := by
  have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  unfold uu FCP.BFSSFixed52.invariantU
  rw [Fin.sum_univ_three, h0, h1, h2, sum_pair (by decide), sum_singleton, sum_empty, add_zero]
  rfl

theorem ss_eq (x : Pt) : ss x = dot (cl x 0) (cl x 0) + dot (cl x 1) (cl x 1) + dot (cl x 2) (cl x 2) := by
  unfold ss dot cl
  rw [Fintype.sum_prod_type_right, Fin.sum_univ_three]
  simp only [pow_two]

theorem dot_row {i j : Fin 9} (h : i ≠ j) (t : ℝ) (x : Pt) (a b : Fin 3) :
    dot (cl (rowRot i j t x) a) (cl (rowRot i j t x) b) = dot (cl x a) (cl x b) := by
  have e : ∑ k, (cl (rowRot i j t x) a k * cl (rowRot i j t x) b k - cl x a k * cl x b k) = 0 := by
    rw [Fintype.sum_eq_add i j h fun k hk => ?_]
    · unfold cl rowRot
      simp only [ite_true, ite_eq_right h.symm]
      linear_combination (x (i, a) * x (i, b) + x (j, a) * x (j, b)) * Real.cos_sq_add_sin_sq t
    · unfold cl rowRot
      simp only [ite_eq_right hk.1, ite_eq_right hk.2, sub_self]
  rw [sum_sub_distrib] at e
  exact sub_eq_zero.mp e

theorem dot_lin (r s : ℝ) (p q w : Fin 9 → ℝ) : dot (fun i => r * p i + s * q i) w = r * dot p w + s * dot q w := by
  unfold dot; rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
theorem dot_lin' (r s : ℝ) (p q w : Fin 9 → ℝ) : dot w (fun i => r * p i + s * q i) = r * dot w p + s * dot w q := by
  rw [dot_comm, dot_lin, dot_comm p, dot_comm q]

theorem col_b (b c : Fin 3) (t : ℝ) (x : Pt) : cl (colRot b c t x) b = fun i => Real.cos t * cl x b i + Real.sin t * cl x c i := by
  funext i; unfold cl colRot; rw [ite_eq_left rfl]
theorem col_c {b c : Fin 3} (h : b ≠ c) (t : ℝ) (x : Pt) : cl (colRot b c t x) c = fun i => -Real.sin t * cl x b i + Real.cos t * cl x c i := by
  funext i; unfold cl colRot; rw [ite_eq_right h.symm, ite_eq_left rfl]
theorem col_d {b c d : Fin 3} (h : d ≠ b) (h' : d ≠ c) (t : ℝ) (x : Pt) : cl (colRot b c t x) d = cl x d := by
  funext i; unfold cl colRot; rw [ite_eq_right h, ite_eq_right h']

theorem ss_inv : Inv ss where
  row i j h t x := by rw [ss_eq, ss_eq]; simp only [dot_row h]
  col b c h t x := by
    have k := Real.cos_sq_add_sin_sq t
    have d : ∀ b c : Fin 3, b ≠ c → ∃ d, d ≠ b ∧ d ≠ c ∧ ∀ F : Fin 3 → ℝ, F 0 + F 1 + F 2 = F b + F c + F d := by
      intro b c h
      fin_cases b <;> fin_cases c <;> first | exact absurd rfl h | skip
      · exact ⟨2, by decide, by decide, fun F => by simp⟩
      · exact ⟨1, by decide, by decide, fun F => by simp; ring⟩
      · exact ⟨2, by decide, by decide, fun F => by simp; ring⟩
      · exact ⟨0, by decide, by decide, fun F => by simp; ring⟩
      · exact ⟨1, by decide, by decide, fun F => by simp; ring⟩
      · exact ⟨0, by decide, by decide, fun F => by simp; ring⟩
    obtain ⟨d, h1, h2, hF⟩ := d b c h
    rw [ss_eq, ss_eq, hF fun a => dot (cl (colRot b c t x) a) (cl (colRot b c t x) a), hF fun a => dot (cl x a) (cl x a)]
    simp only [col_b, col_c h, col_d h1 h2, dot_lin, dot_lin', dot_comm (cl x c) (cl x b)]
    linear_combination (dot (cl x b) (cl x b) + dot (cl x c) (cl x c)) * k

theorem uu_inv : Inv uu where
  row i j h t x := by rw [uu_eq, uu_eq]; simp only [dot_row h]
  col b c h t x := by
    have k := Real.cos_sq_add_sin_sq t
    have d : ∀ b c : Fin 3, b ≠ c → ∃ d, d ≠ b ∧ d ≠ c ∧ ∀ y : Pt, uu y =
        (dot (cl y b) (cl y b) * dot (cl y c) (cl y c) - dot (cl y b) (cl y c) ^ 2) +
        (dot (cl y b) (cl y b) * dot (cl y d) (cl y d) - dot (cl y b) (cl y d) ^ 2) +
        (dot (cl y c) (cl y c) * dot (cl y d) (cl y d) - dot (cl y c) (cl y d) ^ 2) := by
      intro b c h
      fin_cases b <;> fin_cases c <;> first | exact absurd rfl h | skip
      · exact ⟨2, by decide, by decide, fun y => by rw [uu_eq]; rfl⟩
      · exact ⟨1, by decide, by decide, fun y => by rw [uu_eq]; simp only [Fin.zero_eta, Fin.reduceFinMk]; rw [dot_comm (cl y 2) (cl y 1)]; ring⟩
      · exact ⟨2, by decide, by decide, fun y => by rw [uu_eq]; simp only [Fin.zero_eta, Fin.mk_one]; rw [dot_comm (cl y 1) (cl y 0)]; ring⟩
      · exact ⟨0, by decide, by decide, fun y => by rw [uu_eq]; simp only [Fin.mk_one, Fin.reduceFinMk]; rw [dot_comm (cl y 1) (cl y 0), dot_comm (cl y 2) (cl y 0)]; ring⟩
      · exact ⟨1, by decide, by decide, fun y => by rw [uu_eq]; simp only [Fin.zero_eta, Fin.reduceFinMk]; rw [dot_comm (cl y 2) (cl y 0), dot_comm (cl y 2) (cl y 1)]; ring⟩
      · exact ⟨0, by decide, by decide, fun y => by rw [uu_eq]; simp only [Fin.mk_one, Fin.reduceFinMk]; rw [dot_comm (cl y 1) (cl y 0), dot_comm (cl y 2) (cl y 0), dot_comm (cl y 2) (cl y 1)]; ring⟩
    obtain ⟨d, h1, h2, hF⟩ := d b c h
    rw [hF, hF]
    simp only [col_b, col_c h, col_d h1 h2, dot_lin, dot_lin', dot_comm (cl x c) (cl x b)]
    linear_combination ((Real.cos t ^ 2 + Real.sin t ^ 2 + 1) * (dot (cl x b) (cl x b) * dot (cl x c) (cl x c) - dot (cl x b) (cl x c) ^ 2) +
      (dot (cl x b) (cl x b) * dot (cl x d) (cl x d) - dot (cl x b) (cl x d) ^ 2 + (dot (cl x c) (cl x c) * dot (cl x d) (cl x d) - dot (cl x c) (cl x d) ^ 2))) * k

theorem uu_cont : Continuous uu := by
  have : uu = fun x => _ := funext uu_eq
  rw [this]; unfold dot cl; fun_prop

/-! ### Diagonal points -/

def embed (a : Fin 3) : Fin 9 := Fin.castLE (by decide) a

theorem dg_col (σ : Fin 3 → ℝ) (a b : Fin 3) : dot (cl (dg σ) a) (cl (dg σ) b) = if a = b then σ a ^ 2 else 0 := by
  unfold dot cl dg
  rw [sum_eq_single (embed a)]
  · by_cases h : a = b
    · subst h; simp [embed, pow_two]
    · have : ¬ (a.val = b.val) := fun e => h (Fin.ext e)
      simp [embed, h, this]
  · intro i _ hi
    have : ¬ (i.val = a.val) := fun e => hi (Fin.ext e)
    simp [this]
  · exact fun h => absurd (mem_univ _) h

theorem ss_dg (σ) : ss (dg σ) = σ 0 ^ 2 + σ 1 ^ 2 + σ 2 ^ 2 := by rw [ss_eq]; simp only [dg_col, ite_true]
theorem uu_dg (σ) : uu (dg σ) = σ 0 ^ 2 * σ 1 ^ 2 + σ 0 ^ 2 * σ 2 ^ 2 + σ 1 ^ 2 * σ 2 ^ 2 := by
  rw [uu_eq]; simp only [dg_col, ite_true, show ((0 : Fin 3) = 1) = False by simp, show ((0 : Fin 3) = 2) = False by simp,
    show ((1 : Fin 3) = 2) = False by simp, ite_false]; ring

theorem flip (a : Fin 3) (σ : Fin 3 → ℝ) : rowRot (embed a) 3 Real.pi (dg σ) = dg fun b => if b = a then -σ b else σ b := by
  funext ⟨i, b⟩
  unfold rowRot dg embed
  simp only [Real.cos_pi, Real.sin_pi]
  fin_cases a <;> fin_cases b <;> fin_cases i <;> simp [Fin.ext_iff]

theorem swap01 (σ : Fin 3 → ℝ) : colRot 0 1 (Real.pi / 2) (rowRot 0 1 (Real.pi / 2) (dg σ)) = dg ![σ 1, σ 0, σ 2] := by
  funext ⟨i, b⟩
  unfold colRot rowRot dg
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two]
  fin_cases b <;> fin_cases i <;> simp
theorem swap12 (σ : Fin 3 → ℝ) : colRot 1 2 (Real.pi / 2) (rowRot 1 2 (Real.pi / 2) (dg σ)) = dg ![σ 0, σ 2, σ 1] := by
  funext ⟨i, b⟩
  unfold colRot rowRot dg
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two]
  fin_cases b <;> fin_cases i <;> simp

/-! ### The form -/
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem norm_add_rp (a b : V) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * rp a b + ‖b‖ ^ 2 := by
  rw [← rp_self, rp_add_left, rp_add_right, rp_add_right, rp_self, rp_self, rp_comm b a]; ring

/-- `H x = Σ x_p K_p`. -/
def H (K : Fin 9 × Fin 3 → Module.End ℂ V) (x : Pt) : Module.End ℂ V := ∑ p, (x p : ℂ) • K p

theorem H_apply (K : Fin 9 × Fin 3 → Module.End ℂ V) (x : Pt) (w : V) : H K x w = ∑ p, x p • K p w := by
  unfold H; simp only [LinearMap.sum_apply, LinearMap.smul_apply, Complex.coe_smul]

theorem H_smul (K : Fin 9 × Fin 3 → Module.End ℂ V) (x : Pt) (r : ℝ) (w : V) : H K x (r • w) = r • H K x w := by
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul]

theorem H_dg (K : Fin 9 × Fin 3 → Module.End ℂ V) (σ : Fin 3 → ℝ) (w : V) :
    H K (dg σ) w = σ 0 • K (0, 0) w + σ 1 • K (1, 1) w + σ 2 • K (2, 2) w := by
  have h (a : Fin 3) : ∑ i : Fin 9, dg σ (i, a) • K (i, a) w = σ a • K (embed a, a) w := by
    rw [sum_eq_single (embed a)]
    · unfold dg embed; simp
    · intro i _ hi
      have : ¬ (i.val = a.val) := fun e => hi (Fin.ext e)
      unfold dg; simp [this]
    · exact fun h => absurd (mem_univ _) h
  rw [H_apply, Fintype.sum_prod_type_right, Fin.sum_univ_three, h, h, h]; rfl

def quart (K : Fin 9 × Fin 3 → Module.End ℂ V) (v : V) (x : Pt) : ℝ := ‖H K x (H K x v)‖ ^ 2

theorem four_signs (A b c d : V) : ‖A + b + c + d‖ ^ 2 + ‖A - b - c + d‖ ^ 2 + ‖A - b + c - d‖ ^ 2 + ‖A + b - c - d‖ ^ 2 =
    4 * (‖A‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have n (w : V) : -w = (-1 : ℝ) • w := (neg_one_smul ℝ w).symm
  simp only [sub_eq_add_neg, n, norm_add_rp, rp_add_left, rp_smul_left, rp_smul_right, norm_smul, mul_pow]
  norm_num; ring

/-- The quartic form on diagonal points. -/
theorem quart_dg (K : Fin 9 × Fin 3 → Module.End ℂ V) (v : V) (hq : Inv (quart K v)) :
    ∃ a₀ a₁ a₂ k₀₁ k₀₂ k₁₂ : ℝ, ∀ σ, quart K v (dg σ) = a₀ * σ 0 ^ 4 + a₁ * σ 1 ^ 4 + a₂ * σ 2 ^ 4 +
      k₀₁ * (σ 0 ^ 2 * σ 1 ^ 2) + k₀₂ * (σ 0 ^ 2 * σ 2 ^ 2) + k₁₂ * (σ 1 ^ 2 * σ 2 ^ 2) := by
  set A := K (0, 0) (K (0, 0) v) with hA
  set B := K (1, 1) (K (1, 1) v) with hB
  set C := K (2, 2) (K (2, 2) v) with hC
  set P := K (0, 0) (K (1, 1) v) + K (1, 1) (K (0, 0) v) with hP
  set Q := K (0, 0) (K (2, 2) v) + K (2, 2) (K (0, 0) v) with hQ
  set R := K (1, 1) (K (2, 2) v) + K (2, 2) (K (1, 1) v) with hR
  refine ⟨‖A‖ ^ 2, ‖B‖ ^ 2, ‖C‖ ^ 2, 2 * rp A B + ‖P‖ ^ 2, 2 * rp A C + ‖Q‖ ^ 2, 2 * rp B C + ‖R‖ ^ 2, fun σ => ?_⟩
  have e (σ : Fin 3 → ℝ) : quart K v (dg σ) = ‖(σ 0 ^ 2 • A + σ 1 ^ 2 • B + σ 2 ^ 2 • C) + (σ 0 * σ 1) • P + (σ 0 * σ 2) • Q + (σ 1 * σ 2) • R‖ ^ 2 := by
    unfold quart
    have k (r : ℝ) (p) (w : V) : K p (r • w) = r • K p w := by rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
    congr 2
    rw [H_dg, H_dg]; simp only [map_add, k, hA, hB, hC, hP, hQ, hR]; module
  have fl (a : Fin 3) := hq.row (embed a) 3 (by fin_cases a <;> decide) Real.pi (dg σ)
  have f0 := fl 0
  have f1 := fl 1
  have f2 := fl 2
  rw [flip, e, e] at f0 f1 f2
  simp only [ite_true, show ((1 : Fin 3) = 0) = False by simp, show ((2 : Fin 3) = 0) = False by simp, show ((0 : Fin 3) = 1) = False by simp,
    show ((2 : Fin 3) = 1) = False by simp, show ((0 : Fin 3) = 2) = False by simp, show ((1 : Fin 3) = 2) = False by simp, ite_false,
    neg_sq, neg_mul, mul_neg, neg_smul, ← sub_eq_add_neg] at f0 f1 f2
  have s := four_signs (σ 0 ^ 2 • A + σ 1 ^ 2 • B + σ 2 ^ 2 • C) ((σ 0 * σ 1) • P) ((σ 0 * σ 2) • Q) ((σ 1 * σ 2) • R)
  rw [f0, f1, f2] at s
  have s' : quart K v (dg σ) = ‖σ 0 ^ 2 • A + σ 1 ^ 2 • B + σ 2 ^ 2 • C‖ ^ 2 + ‖(σ 0 * σ 1) • P‖ ^ 2 + ‖(σ 0 * σ 2) • Q‖ ^ 2 + ‖(σ 1 * σ 2) • R‖ ^ 2 := by
    rw [e]; linarith
  rw [s']
  simp only [norm_add_rp, rp_add_left, rp_smul_left, rp_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- **Invariant quartic forms are `α s² + β u`.** -/
theorem quartic_form (K : Fin 9 × Fin 3 → Module.End ℂ V) (v : V) (hq : Inv (quart K v)) (hc : Continuous (quart K v)) :
    ∃ α β : ℝ, ∀ x, quart K v x = α * ss x ^ 2 + β * uu x := by
  obtain ⟨a₀, a₁, a₂, k₀₁, k₀₂, k₁₂, h⟩ := quart_dg K v hq
  have s1 (σ) : quart K v (dg ![σ 1, σ 0, σ 2]) = quart K v (dg σ) := by
    rw [← swap01, hq.col 0 1 (by decide), hq.row 0 1 (by decide)]
  have s2 (σ) : quart K v (dg ![σ 0, σ 2, σ 1]) = quart K v (dg σ) := by
    rw [← swap12, hq.col 1 2 (by decide), hq.row 1 2 (by decide)]
  have e1 := s1 ![1, 0, 0]
  have e2 := s2 ![0, 1, 0]
  have e3 := s2 ![1, 1, 0]
  have e4 := s1 ![1, 0, 1]
  simp only [h] at e1 e2 e3 e4
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e2 e3 e4
  refine ⟨a₀, k₀₁ - 2 * a₀, fun x => ?_⟩
  obtain ⟨σ, h1, h2, h3⟩ := diagonal hc uu_cont hq uu_inv ss_inv x
  rw [← h1, ← h2, ← h3, h, ss_dg, uu_dg]
  have q1 : a₁ = a₀ := by linarith
  have q2 : a₂ = a₀ := by linarith
  have q3 : k₀₂ = k₀₁ := by linarith
  have q4 : k₁₂ = k₀₁ := by linarith
  rw [q1, q2, q3, q4]; ring

#print axioms quartic_form

end
end FCP.QuarticForm
