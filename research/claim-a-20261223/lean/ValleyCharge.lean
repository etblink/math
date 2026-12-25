import FiveCharges
import ValleyVector

/-! LOCAL CANDIDATE, not qualified. One charge at a point near the valley, as a finite sum, with its leading terms removed.

At a point `x` with `x_1 = ρ q`, `|q| = 1`, let a function have the value `y` and first derivatives `D`. If `y` satisfies the valley condition and `D` is the derivative of the transverse
Gaussian and of the phase `exp(i k ρ)`, up to remainders `r`, then the charge is `μ y` up to `Σ |r| + Σ_{i,j ≠ 1} |x_i × x_j| |y|`. -/
set_option autoImplicit false

namespace FCP.ValleyCharge
noncomputable section
open Complex FCP.ValleyAlgebra FCP.ValleyVector FCP.FiveCharges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (θ : Fin 16 → Fin 3 → (E →L[ℂ] E))

/-- The charge at one point, in the form of the upstream formula. -/
def chargeAt (α : Fin 16) (D : Fin 9 → Fin 3 → E) (x : Fin 9 → Fin 3 → ℝ) (y : E) : E :=
  (∑ i : Fin 9, ∑ A : Fin 3, ∑ β : Fin 16, (-I * (FCP.BFSSGamma9.gamma i α β : ℂ)) • θ β A (D i A)) +
  ∑ i : Fin 9, ∑ j : Fin 9, ∑ A : Fin 3, ∑ B : Fin 3, ∑ C : Fin 3, ∑ β : Fin 16,
    ((((1 / 2 : ℝ) * (Real.sqrt 2 * FCP.BFSSSU2.epsilon3 A B C) * ((1 / 2 : ℝ) • (FCP.BFSSGamma9.gamma i * FCP.BFSSGamma9.gamma j - FCP.BFSSGamma9.gamma j * FCP.BFSSGamma9.gamma i)) α β : ℝ) : ℂ) *
      (x i B : ℂ) * (x j C : ℂ)) • θ β A y

/-- One term of the commutator part. -/
def pot (α : Fin 16) (x : Fin 9 → Fin 3 → ℝ) (y : E) (i j : Fin 9) : E :=
  if i = j then 0 else ((Real.sqrt 2 / 2 * ((sgn i α * sgn j (col i α) : ℤ) : ℝ) : ℝ) : ℂ) • dot (θ (col j (col i α))) (cr (x i) (x j)) y

theorem cl_eq (b : Fin 16) : cl b = col 1 b := by revert b; decide
theorem sg_eq (b : Fin 16) : sg b = sgn 1 b := by revert b; decide
theorem gamma_anti (i j : Fin 9) (h : i ≠ j) (α : Fin 16) : col j (col i α) = col i (col j α) ∧ sgn j α * sgn i (col j α) = -(sgn i α * sgn j (col i α)) := by
  revert i j α; decide

theorem two_entry (i j : Fin 9) (α β : Fin 16) : ((1 / 2 : ℝ) • (FCP.BFSSGamma9.gamma i * FCP.BFSSGamma9.gamma j - FCP.BFSSGamma9.gamma j * FCP.BFSSGamma9.gamma i)) α β =
    if i = j then 0 else if col j (col i α) = β then ((sgn i α * sgn j (col i α) : ℤ) : ℝ) else 0 := by
  rw [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  by_cases h : i = j
  · rw [ite_eq_left h, h, sub_self, mul_zero]
  · obtain ⟨h1, h2⟩ := gamma_anti i j h α
    rw [ite_eq_right h, product_entry, product_entry, ← h1, h2]
    split_ifs
    · push_cast; ring
    · ring

variable {θ}

theorem chargeAt_eq (α : Fin 16) (D : Fin 9 → Fin 3 → E) (x : Fin 9 → Fin 3 → ℝ) (y : E) :
    chargeAt θ α D x y = (∑ i, (-I * (sgn i α : ℂ)) • ∑ A, θ (col i α) A (D i A)) + ∑ i, ∑ j, pot θ α x y i j := by
  unfold chargeAt
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_eq_single (col i α), gamma_entry, ite_eq_left rfl]
    · push_cast; rfl
    · intro β _ hβ; rw [gamma_entry, ite_eq_right (Ne.symm hβ), Complex.ofReal_zero, mul_zero, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 : ∀ A B C, ∑ β : Fin 16, ((((1 / 2 : ℝ) * (Real.sqrt 2 * FCP.BFSSSU2.epsilon3 A B C) * ((1 / 2 : ℝ) • (FCP.BFSSGamma9.gamma i * FCP.BFSSGamma9.gamma j -
        FCP.BFSSGamma9.gamma j * FCP.BFSSGamma9.gamma i)) α β : ℝ) : ℂ) * (x i B : ℂ) * (x j C : ℂ)) • θ β A y =
        if i = j then 0 else ((Real.sqrt 2 / 2 * ((sgn i α * sgn j (col i α) : ℤ) : ℝ) : ℝ) : ℂ) • ((FCP.BFSSSU2.epsilon3 A B C * (x i B * x j C) : ℝ) : ℂ) • θ (col j (col i α)) A y := fun A B C => by
      by_cases h : i = j
      · rw [ite_eq_left h]
        refine Finset.sum_eq_zero fun β _ => ?_
        rw [two_entry, ite_eq_left h, mul_zero, Complex.ofReal_zero, zero_mul, zero_mul, zero_smul]
      · rw [ite_eq_right h, Finset.sum_eq_single (col j (col i α)), two_entry, ite_eq_right h, ite_eq_left rfl, smul_smul]
        · congr 1; push_cast; ring
        · intro β _ hβ; rw [two_entry, ite_eq_right h, ite_eq_right (Ne.symm hβ), mul_zero, Complex.ofReal_zero, zero_mul, zero_mul, zero_smul]
        · intro h; exact absurd (Finset.mem_univ _) h
    simp only [h1]
    unfold pot
    by_cases h : i = j
    · simp only [ite_eq_left h, Finset.sum_const_zero]
    · simp only [ite_eq_right h, ← Finset.smul_sum]
      congr 1
      change _ = (cr (x i) (x j) 0 : ℂ) • θ (col j (col i α)) 0 y + (cr (x i) (x j) 1 : ℂ) • θ (col j (col i α)) 1 y + (cr (x i) (x j) 2 : ℂ) • θ (col j (col i α)) 2 y
      simp only [Fin.sum_univ_three, FCP.BFSSSU2.epsilon3, cr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, one_mul, Complex.ofReal_zero, zero_smul, add_zero, zero_add]
      push_cast
      module

theorem dot_scale (T : Fin 3 → (E →L[ℂ] E)) (c : ℝ) (m : Fin 3 → ℝ) : dot T (fun A => c * m A) = (c : ℂ) • dot T m := by unfold dot; push_cast; module

/-- A Majorana operator does not increase the norm. -/
theorem theta_le (h : CAR θ) (hs : ∀ b A x y, inner ℂ (θ b A x) y = inner ℂ x (θ b A y)) (b : Fin 16) (A : Fin 3) (y : E) : ‖θ b A y‖ ≤ ‖y‖ := by
  have h1 := h b b A A
  rw [ite_eq_left ⟨rfl, rfl⟩] at h1
  have h2 : θ b A (θ b A y) + θ b A (θ b A y) = y := congrArg (fun T : E →L[ℂ] E => T y) h1
  have h3 : inner ℂ (θ b A y) (θ b A y) + inner ℂ (θ b A y) (θ b A y) = inner ℂ y y := by
    rw [hs, ← inner_add_right, h2]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h3
  have h4 : ‖θ b A y‖ ^ 2 + ‖θ b A y‖ ^ 2 = ‖y‖ ^ 2 := by exact_mod_cast h3
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖θ b A y‖]) (norm_nonneg _)

theorem dot_le (h : ∀ b A (y : E), ‖θ b A y‖ ≤ ‖y‖) (b : Fin 16) (m : Fin 3 → ℝ) (y : E) : ‖dot (θ b) m y‖ ≤ (∑ A, |m A|) * ‖y‖ := by
  change ‖(m 0 : ℂ) • θ b 0 y + (m 1 : ℂ) • θ b 1 y + (m 2 : ℂ) • θ b 2 y‖ ≤ _
  have h1 : ∀ A, ‖(m A : ℂ) • θ b A y‖ ≤ |m A| * ‖y‖ := fun A => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (h b A y) (abs_nonneg _)
  rw [Fin.sum_univ_three, add_mul, add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (h1 0) (h1 1))) (h1 2))

theorem sgn_abs (i : Fin 9) (α : Fin 16) : |sgn i α| = 1 := by revert i α; decide

theorem sgn_norm (i : Fin 9) (α : Fin 16) : ‖(sgn i α : ℂ)‖ = 1 := by
  rw [Complex.norm_intCast]; exact_mod_cast sgn_abs i α

theorem pot_le (h : ∀ b A (y : E), ‖θ b A y‖ ≤ ‖y‖) (α : Fin 16) (x : Fin 9 → Fin 3 → ℝ) (y : E) (i j : Fin 9) : ‖pot θ α x y i j‖ ≤ (∑ A, |cr (x i) (x j) A|) * ‖y‖ := by
  unfold pot
  split_ifs
  · rw [norm_zero]; positivity
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have h1 : |((sgn i α * sgn j (col i α) : ℤ) : ℝ)| = 1 := by
      rw [← Int.cast_abs, abs_mul, sgn_abs, sgn_abs]; norm_num
    have h2 : |Real.sqrt 2 / 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by norm_num)]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [h1, mul_one]
    exact (mul_le_mul h2 (dot_le h _ _ _) (norm_nonneg _) (by norm_num)).trans (le_of_eq (one_mul _))

/-- **The charge near the valley.** -/
theorem charge_valley [CompleteSpace E] (h : ∀ b A (y : E), ‖θ b A y‖ ≤ ‖y‖) (α : Fin 16) {x : Fin 9 → Fin 3 → ℝ} {q : Fin 3 → ℝ} {ρ k σ : ℝ} (hq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1) (hx : x 1 = fun A => ρ * q A)
    {y : E} (hc : ∀ b m, q 0 * m 0 + q 1 * m 1 + q 2 * m 2 = 0 → ValleyAlgebra.cond θ b q m y = 0) (hl : light θ (cl α) q y = (σ : ℂ) • y) {D r : Fin 9 → Fin 3 → E}
    (h1 : ∀ A, D 1 A = (I * ((k * q A : ℝ) : ℂ)) • y + r 1 A) (h2 : ∀ j, j ≠ 1 → ∀ A, D j A = ((Real.sqrt 2 * ρ * cr q (cr q (x j)) A : ℝ) : ℂ) • y + r j A) :
    ‖chargeAt θ α D x y - ((k * (sg α : ℝ) * σ / Real.sqrt 2 : ℝ) : ℂ) • y‖ ≤ (∑ i, ∑ A, ‖r i A‖) + ∑ i, ∑ j, if i ≠ 1 ∧ j ≠ 1 then (∑ A, |cr (x i) (x j) A|) * ‖y‖ else 0 := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  let R : Fin 9 → E := fun i => (-I * (sgn i α : ℂ)) • ∑ A, θ (col i α) A (r i A)
  have e1 : (-I * (sgn 1 α : ℂ)) • ∑ A, θ (col 1 α) A (D 1 A) = ((k * (sg α : ℝ) * σ / Real.sqrt 2 : ℝ) : ℂ) • y + R 1 := by
    have a1 : dot (θ (cl α)) q y = ((σ / Real.sqrt 2 : ℝ) : ℂ) • y := by
      have a2 : dot (θ (cl α)) q y = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • light θ (cl α) q y := by
        unfold light
        change _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ((Real.sqrt 2 : ℝ) : ℂ) • dot (θ (cl α)) q y
        rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hs2.ne', Complex.ofReal_one, one_smul]
      rw [a2, hl, smul_smul, ← Complex.ofReal_mul]; congr 2; ring
    have a3 : ∑ A, θ (col 1 α) A (D 1 A) = (I * (k : ℂ)) • dot (θ (cl α)) q y + ∑ A, θ (col 1 α) A (r 1 A) := by
      rw [cl_eq]
      change _ = (I * (k : ℂ)) • ((q 0 : ℂ) • θ (col 1 α) 0 y + (q 1 : ℂ) • θ (col 1 α) 1 y + (q 2 : ℂ) • θ (col 1 α) 2 y) + _
      simp only [h1, map_add, map_smul, Finset.sum_add_distrib, Fin.sum_univ_three]
      push_cast; module
    rw [a3, smul_add, a1, smul_smul, smul_smul]
    congr 2
    rw [sg_eq]; push_cast
    linear_combination (-(sgn 1 α : ℂ) * k * (σ / (Real.sqrt 2 : ℂ))) * I_mul_I
  have e2 : ∀ j, j ≠ 1 → (-I * (sgn j α : ℂ)) • ∑ A, θ (col j α) A (D j A) + (pot θ α x y 1 j + pot θ α x y j 1) = R j := fun j hj => by
    obtain ⟨g1, g2⟩ := gamma_anti 1 j (Ne.symm hj) α
    have a1 : cr (x 1) (x j) = fun A => ρ * cr q (x j) A := by rw [hx]; funext A; fin_cases A <;> simp [cr] <;> ring
    have a2 : cr (x j) (x 1) = fun A => -(ρ * cr q (x j) A) := by rw [hx]; funext A; fin_cases A <;> simp [cr] <;> ring
    let m : Fin 3 → ℝ := fun A => -cr q (cr q (x j)) A
    have a3 : q 0 * m 0 + q 1 * m 1 + q 2 * m 2 = 0 := by simp [m, cr]; ring
    have a4 : cr q m = cr q (x j) := by
      funext A; fin_cases A
      · simp [m, cr]; linear_combination (q 1 * x j 2 - q 2 * x j 1) * hq
      · simp [m, cr]; linear_combination (q 2 * x j 0 - q 0 * x j 2) * hq
      · simp [m, cr]; linear_combination (q 0 * x j 1 - q 1 * x j 0) * hq
    have a5 := hc (col j α) m a3
    unfold ValleyAlgebra.cond at a5
    rw [a4] at a5
    have a6 : I • dot (θ (col j α)) m y - (sg (col j α) : ℂ) • dot (θ (cl (col j α))) (cr q (x j)) y = 0 := a5
    have a7 : ∑ A, θ (col j α) A (D j A) = -((Real.sqrt 2 * ρ : ℝ) : ℂ) • dot (θ (col j α)) m y + ∑ A, θ (col j α) A (r j A) := by
      change _ = -((Real.sqrt 2 * ρ : ℝ) : ℂ) • ((m 0 : ℂ) • θ (col j α) 0 y + (m 1 : ℂ) • θ (col j α) 1 y + (m 2 : ℂ) • θ (col j α) 2 y) + _
      simp only [h2 j hj, map_add, map_smul, Finset.sum_add_distrib, Fin.sum_univ_three, m]
      push_cast; module
    have a8 : pot θ α x y 1 j + pot θ α x y j 1 = -((Real.sqrt 2 * ρ * (sgn j α : ℝ) * (sg (col j α) : ℝ) : ℝ) : ℂ) • dot (θ (cl (col j α))) (cr q (x j)) y := by
      unfold pot
      rw [ite_eq_right (Ne.symm hj), ite_eq_right hj, a1, a2, g1, cl_eq, sg_eq]
      have g3 : sgn 1 α * sgn j (col 1 α) = -(sgn j α * sgn 1 (col j α)) := by rw [g2, neg_neg]
      rw [g3]
      rw [dot_neg, dot_scale]
      change ((_ : ℝ) : ℂ) • ((ρ : ℂ) • dot (θ (col 1 (col j α))) (cr q (x j)) y) + ((_ : ℝ) : ℂ) • -((ρ : ℂ) • dot (θ (col 1 (col j α))) (cr q (x j)) y) = _
      push_cast; module
    have a9 : (sg (col j α) : ℂ) • dot (θ (cl (col j α))) (cr q (x j)) y = I • dot (θ (col j α)) m y := (sub_eq_zero.mp a6).symm
    have b1 : -((Real.sqrt 2 * ρ * (sgn j α : ℝ) * (sg (col j α) : ℝ) : ℝ) : ℂ) • dot (θ (cl (col j α))) (cr q (x j)) y =
        -((Real.sqrt 2 * ρ * (sgn j α : ℝ) : ℝ) : ℂ) • I • dot (θ (col j α)) m y := by
      rw [← a9, smul_smul]; congr 1; push_cast; ring
    rw [a7, a8, b1]
    simp only [R]
    push_cast; module
  -- collect
  have e3 : chargeAt θ α D x y = ((k * (sg α : ℝ) * σ / Real.sqrt 2 : ℝ) : ℂ) • y + (∑ i, R i + ∑ i : Fin 8, ∑ j : Fin 8, pot θ α x y ((1 : Fin 9).succAbove i) ((1 : Fin 9).succAbove j)) := by
    rw [chargeAt_eq, Fin.sum_univ_succAbove _ (1 : Fin 9), Fin.sum_univ_succAbove (fun i => ∑ j, pot θ α x y i j) (1 : Fin 9), Fin.sum_univ_succAbove (fun j => pot θ α x y 1 j) (1 : Fin 9),
      Fin.sum_univ_succAbove R (1 : Fin 9), e1]
    have a1 : pot θ α x y 1 1 = 0 := by unfold pot; exact ite_eq_left rfl
    have a2 : ∀ i : Fin 8, ∑ j, pot θ α x y ((1 : Fin 9).succAbove i) j = pot θ α x y ((1 : Fin 9).succAbove i) 1 + ∑ j : Fin 8, pot θ α x y ((1 : Fin 9).succAbove i) ((1 : Fin 9).succAbove j) :=
      fun i => Fin.sum_univ_succAbove _ (1 : Fin 9)
    simp only [a1, a2, Finset.sum_add_distrib, zero_add]
    have a3 : (∑ i : Fin 8, (-I * (sgn ((1 : Fin 9).succAbove i) α : ℂ)) • ∑ A, θ (col ((1 : Fin 9).succAbove i) α) A (D ((1 : Fin 9).succAbove i) A)) +
        (∑ j : Fin 8, pot θ α x y 1 ((1 : Fin 9).succAbove j) + ∑ i : Fin 8, pot θ α x y ((1 : Fin 9).succAbove i) 1) = ∑ i : Fin 8, R ((1 : Fin 9).succAbove i) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => e2 _ (Fin.succAbove_ne _ _)
    rw [← a3]; abel
  have hR : ∀ i, ‖R i‖ ≤ ∑ A, ‖r i A‖ := fun i => by
    simp only [R]
    rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, sgn_norm, one_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ => h _ _ _)
  rw [e3, add_sub_cancel_left]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hR i)) ?_)
  have hp : ∀ i j, 0 ≤ (if i ≠ (1 : Fin 9) ∧ j ≠ (1 : Fin 9) then (∑ A, |cr (x i) (x j) A|) * ‖y‖ else 0) := fun i j => by split_ifs <;> positivity
  rw [Fin.sum_univ_succAbove (fun i => ∑ j, if i ≠ 1 ∧ j ≠ 1 then (∑ A, |cr (x i) (x j) A|) * ‖y‖ else 0) (1 : Fin 9)]
  refine (norm_sum_le _ _).trans (le_add_of_nonneg_of_le (Finset.sum_nonneg fun j _ => hp 1 j) (Finset.sum_le_sum fun i _ => ?_))
  rw [Fin.sum_univ_succAbove _ (1 : Fin 9)]
  refine (norm_sum_le _ _).trans (le_add_of_nonneg_of_le (hp _ 1) (Finset.sum_le_sum fun j _ => ?_))
  rw [ite_eq_left ⟨Fin.succAbove_ne _ _, Fin.succAbove_ne _ _⟩]
  exact pot_le h α x y _ _

#print axioms chargeAt_eq
#print axioms theta_le
#print axioms charge_valley
end
end FCP.ValleyCharge
