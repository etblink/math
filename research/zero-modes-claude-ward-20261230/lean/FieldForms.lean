import GramAction

/-! LOCAL CANDIDATE, not qualified. Mass, `τ` and Ward contractions of the degree one, two and three fields.

Same setting as `GramAction`. With `m = (160/3)‖v‖²`, `s = Σ x²`, `u` the literal second invariant:
* `quart_value`: `‖H²v‖² = α s² + β u`, `α = ‖K₈₀² v‖²`, `116 α + 32 β = 15968 m`;
* `tau22`: `Σ_e ‖∂_e(H²v)‖² = 5104 m s`;  `tau13`: `Σ_e ⟪∂_e(Hv), ∂_e(H³v)⟫ = 3992 m s`;
* `ward_field`: `Σ_p x_p Σ_q B_pq K_q v = -16 H v`.
`β` is fixed by an exact second difference of the quartic at the anchor, summed over the 27 directions; no
derivative is used. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

namespace FCP.FieldForms
noncomputable section
open Finset FCP.ColourSpin FCP.CasimirAlgebra FCP.SeedAction FCP.DiagonalForm FCP.QuarticForm FCP.ReducedTrial FCP.GramAction
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem rp_sum_left {κ : Type*} (s : Finset κ) (f : κ → V) (b : V) : rp (∑ i ∈ s, f i) b = ∑ i ∈ s, rp (f i) b := by
  rw [rp, sum_inner, map_sum]; rfl
theorem rp_sum_right {κ : Type*} (s : Finset κ) (f : κ → V) (b : V) : rp b (∑ i ∈ s, f i) = ∑ i ∈ s, rp b (f i) := by
  rw [rp, inner_sum, map_sum]; rfl
theorem rp_sym {T : Module.End ℂ V} (h : Sym T) (a b : V) : rp (T a) b = rp a (T b) := by unfold rp; rw [h]
theorem k_real (T : Module.End ℂ V) (r : ℝ) (w : V) : T (r • w) = r • T w := by
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul]

/-! ### Points near the anchor -/

/-- `e₈₀ + t e_p`. -/
def pt (t : ℝ) (p : Fin 9 × Fin 3) : Pt := fun q => (if q = (8, 0) then 1 else 0) + t * (if q = p then 1 else 0)

theorem ss_pt (t : ℝ) (p : Fin 9 × Fin 3) : ss (pt t p) = if p = (8, 0) then (1 + t) ^ 2 else 1 + t ^ 2 := by
  have h : ss (pt t p) = 1 + 2 * t * (if p = (8, 0) then 1 else 0) + t ^ 2 := by
    unfold ss pt
    have e (q : Fin 9 × Fin 3) : ((if q = (8, 0) then (1 : ℝ) else 0) + t * (if q = p then 1 else 0)) ^ 2 =
        (if q = (8, 0) then 1 else 0) + 2 * t * (if q = p then (if q = (8, 0) then 1 else 0) else 0) + t ^ 2 * (if q = p then 1 else 0) := by
      split_ifs <;> ring
    simp only [e, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true]; ring
  rw [h]; split_ifs <;> ring

/-- Indicator. -/
def ind {ι : Type*} [DecidableEq ι] (i k : ι) : ℝ := if k = i then 1 else 0

theorem ind_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) : ∑ k, ind i k * ind j k = ind i j := by
  unfold ind; simp [eq_comm]

theorem pt_ind (t : ℝ) (i : Fin 9) (c : Fin 3) (k : Fin 9) (a : Fin 3) : pt t (i, c) (k, a) = ind 8 k * ind 0 a + t * (ind i k * ind c a) := by
  unfold pt ind; simp only [Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero]
  split_ifs <;> simp

theorem uu_pt (t : ℝ) (p : Fin 9 × Fin 3) : uu (pt t p) = if p.1 ≠ 8 ∧ p.2 ≠ 0 then t ^ 2 else 0 := by
  obtain ⟨i, c⟩ := p
  have d (a b : Fin 3) : dot (cl (pt t (i, c)) a) (cl (pt t (i, c)) b) = ind 0 a * ind 0 b + t * ind 8 i * (ind 0 a * ind c b + ind c a * ind 0 b) + t ^ 2 * (ind c a * ind c b) := by
    unfold dot cl; simp only [pt_ind]
    have e (k : Fin 9) : (ind 8 k * ind 0 a + t * (ind i k * ind c a)) * (ind 8 k * ind 0 b + t * (ind i k * ind c b)) =
        (ind 8 k * ind 8 k) * (ind 0 a * ind 0 b) + (ind 8 k * ind i k) * (t * (ind 0 a * ind c b + ind c a * ind 0 b)) + (ind i k * ind i k) * (t ^ 2 * (ind c a * ind c b)) := by ring
    simp only [e, sum_add_distrib, ← sum_mul, ind_sum]
    have o (i : Fin 9) : ind i i = 1 := ite_eq_left rfl
    rw [o, o]; ring
  rw [uu_eq]; simp only [d]
  by_cases hi : i = 8 <;> fin_cases c <;> simp [hi, ind]

variable {θ : Idx → Module.End ℂ V} (car : ∀ x y, θ x * θ y + θ y * θ x = if x = y then 1 else 0) (sa : ∀ x, Sym (θ x))
variable {v : V} (hS : ∀ i j, S θ i j v = 0) (hC : ∀ a, C θ a v = 0)

theorem H_pt (t : ℝ) (p : Fin 9 × Fin 3) (w : V) : H (K θ) (pt t p) w = K θ (8, 0) w + t • K θ p w := by
  rw [H_apply]; unfold pt
  simp only [add_smul, mul_smul, ite_smul, one_smul, zero_smul, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← smul_sum]

theorem two_signs (A B D : V) : ‖A + B + D‖ ^ 2 + ‖A - B + D‖ ^ 2 = 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖D‖ ^ 2) + 4 * rp A D := by
  have n (w : V) : -w = (-1 : ℝ) • w := (neg_one_smul ℝ w).symm
  simp only [sub_eq_add_neg, n, norm_add_rp, rp_add_left, rp_smul_left, rp_smul_right, norm_smul, mul_pow]
  norm_num; ring

include car sa hS hC

/-- `Re ⟪Hₓv, H_y v⟫ = m x·y`. -/
theorem mass11 (x y : Pt) : rp (H (K θ) x v) (H (K θ) y v) = 160 / 3 * ‖v‖ ^ 2 * ∑ p, x p * y p := by
  have g (p q) : rp (K θ p v) (K θ q v) = if p = q then 160 / 3 * ‖v‖ ^ 2 else 0 := by
    unfold rp; rw [gram_one car sa hS hC]; split_ifs
    · exact Complex.ofReal_re _
    · exact Complex.zero_re
  rw [H_apply, H_apply]
  simp only [rp_sum_left, rp_sum_right, rp_smul_left, rp_smul_right, g, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, mul_sum]
  exact sum_congr rfl fun p _ => by ring

theorem norm11 (x : Pt) : ‖H (K θ) x v‖ ^ 2 = 160 / 3 * ‖v‖ ^ 2 * ss x := by
  rw [← rp_self, mass11 car sa hS hC]; unfold ss; simp only [pow_two]

/-- `Σ_e ‖Hₓ K_e v‖² = 1288 m s`. -/
theorem inner_sum2 (x : Pt) : ∑ e, ‖H (K θ) x (K θ e v)‖ ^ 2 = 1288 * (160 / 3 * ‖v‖ ^ 2) * ss x := by
  have g (p q) : ∑ e, rp (K θ p (K θ e v)) (K θ q (K θ e v)) = if p = q then 1288 * (160 / 3) * ‖v‖ ^ 2 else 0 := by
    have := congrArg Complex.re (gram_two car sa hS hC p q)
    rw [Complex.re_sum] at this
    refine Eq.trans this ?_
    split_ifs
    · exact Complex.ofReal_re _
    · exact Complex.zero_re
  have e1 (e) : ‖H (K θ) x (K θ e v)‖ ^ 2 = ∑ p, ∑ q, x p * x q * rp (K θ q (K θ e v)) (K θ p (K θ e v)) := by
    rw [← rp_self, H_apply]
    simp only [rp_sum_left, rp_sum_right, rp_smul_left, rp_smul_right]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
  simp only [e1]
  rw [sum_comm]
  have e2 (p) : ∑ e, ∑ q, x p * x q * rp (K θ q (K θ e v)) (K θ p (K θ e v)) = x p * x p * (1288 * (160 / 3) * ‖v‖ ^ 2) := by
    rw [sum_comm]; simp only [← mul_sum, g, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  simp only [e2]; unfold ss; rw [mul_sum]
  exact sum_congr rfl fun p _ => by ring

/-- The Casimir sum on the field. -/
theorem K2H (x : Pt) : ∑ e, K θ e (K θ e (H (K θ) x v)) = (1288 : ℝ) • H (K θ) x v := by
  rw [H_apply]; simp only [map_sum, k_real]
  rw [sum_comm, smul_sum]; refine sum_congr rfl fun p _ => ?_
  rw [← smul_sum, K2K car hS hC, smul_comm, ← Complex.coe_smul (1288 : ℝ)]; norm_num
theorem KHK (x : Pt) : ∑ e, K θ e (H (K θ) x (K θ e v)) = (1264 : ℝ) • H (K θ) x v := by
  simp only [H_apply, map_sum, k_real]
  rw [sum_comm, smul_sum]; refine sum_congr rfl fun p _ => ?_
  rw [← smul_sum, KKK car hS hC, smul_comm, ← Complex.coe_smul (1264 : ℝ)]; norm_num
theorem K2v : ∑ e, K θ e (K θ e v) = (1440 : ℝ) • v := by
  rw [K2 car hS hC, ← Complex.coe_smul (1440 : ℝ)]; norm_num

/-- **`τ` of the degree-two field.** -/
theorem tau22 (x : Pt) : ∑ e, ‖K θ e (H (K θ) x v) + H (K θ) x (K θ e v)‖ ^ 2 = 5104 * (160 / 3 * ‖v‖ ^ 2) * ss x := by
  have k := K_sym sa
  have h := H_sym sa x
  simp only [norm_add_rp, sum_add_distrib, ← mul_sum]
  rw [inner_sum2 car sa hS hC]
  have a : ∑ e, ‖K θ e (H (K θ) x v)‖ ^ 2 = 1288 * ‖H (K θ) x v‖ ^ 2 := by
    simp only [← rp_self]
    rw [sum_congr rfl fun e _ => rp_sym (k e) _ _, ← rp_sum_right, K2H car sa hS hC, rp_smul_right]
  have b : ∑ e, rp (K θ e (H (K θ) x v)) (H (K θ) x (K θ e v)) = 1264 * ‖H (K θ) x v‖ ^ 2 := by
    rw [sum_congr rfl fun e _ => rp_sym (k e) _ _, ← rp_sum_right, KHK car sa hS hC, rp_smul_right, rp_self]
  rw [a, b, norm11 car sa hS hC]; ring

/-- **`τ` between degrees one and three.** -/
theorem tau13 (x : Pt) : ∑ e, rp (K θ e v) (K θ e (H (K θ) x (H (K θ) x v)) + H (K θ) x (K θ e (H (K θ) x v)) + H (K θ) x (H (K θ) x (K θ e v))) =
    3992 * (160 / 3 * ‖v‖ ^ 2) * ss x := by
  have k := K_sym sa
  have h := H_sym sa x
  simp only [rp_add_right, sum_add_distrib]
  have a : ∑ e, rp (K θ e v) (K θ e (H (K θ) x (H (K θ) x v))) = 1440 * ‖H (K θ) x v‖ ^ 2 := by
    rw [sum_congr rfl fun e _ => (rp_sym (k e) (K θ e v) _).symm, ← rp_sum_left, K2v car sa hS hC, rp_smul_left, ← rp_sym h, rp_self]
  have b : ∑ e, rp (K θ e v) (H (K θ) x (K θ e (H (K θ) x v))) = 1264 * ‖H (K θ) x v‖ ^ 2 := by
    have z (e) : rp (K θ e v) (H (K θ) x (K θ e (H (K θ) x v))) = rp (K θ e (H (K θ) x (K θ e v))) (H (K θ) x v) := by
      rw [← rp_sym h, ← rp_sym (k e)]
    simp only [z]; rw [← rp_sum_left, KHK car sa hS hC, rp_smul_left, rp_self]
  have c : ∑ e, rp (K θ e v) (H (K θ) x (H (K θ) x (K θ e v))) = 1288 * (160 / 3 * ‖v‖ ^ 2) * ss x := by
    rw [sum_congr rfl fun e _ => (rp_sym h (K θ e v) _).symm]; simp only [rp_self]; exact inner_sum2 car sa hS hC x
  rw [a, b, c, norm11 car sa hS hC]; ring

/-- Mass between degrees one and three. -/
theorem mass13 (x : Pt) : rp (H (K θ) x v) (H (K θ) x (H (K θ) x (H (K θ) x v))) = quart (K θ) v x := by
  rw [← rp_sym (H_sym sa x), rp_self]; rfl

/-- **The quartic form**, with both coefficients. -/
theorem quart_value : ∃ β : ℝ, 116 * ‖K θ (8, 0) (K θ (8, 0) v)‖ ^ 2 + 32 * β = 15968 * (160 / 3 * ‖v‖ ^ 2) ∧
    ∀ x, quart (K θ) v x = ‖K θ (8, 0) (K θ (8, 0) v)‖ ^ 2 * ss x ^ 2 + β * uu x := by
  obtain ⟨α, β, h⟩ := quartic_form (K θ) v (quart_inv car sa hS hC) (quart_cont car sa hS hC)
  have h0 : ‖K θ (8, 0) (K θ (8, 0) v)‖ ^ 2 = α := by
    have := h (pt 0 (0, 0))
    unfold quart at this
    rw [ss_pt, uu_pt, H_pt, H_pt] at this
    simpa using this
  refine ⟨β, ?_, fun x => by rw [h0, h]⟩
  rw [h0]
  set o := K θ (8, 0) with ho
  have e1 (p : Fin 9 × Fin 3) : quart (K θ) v (pt 1 p) + quart (K θ) v (pt (-1) p) =
      2 * (α + ‖K θ p (o v) + o (K θ p v)‖ ^ 2 + α) + 4 * rp (o (o v)) (K θ p (K θ p v)) := by
    have hp : ‖K θ p (K θ p v)‖ ^ 2 = α := by
      have : quart (K θ) v (fun q => if q = p then 1 else 0) = α := by
        have u0 : uu (fun q => if q = p then 1 else 0) = 0 := by
          have r (a b : Fin 3) : dot (cl (fun q => if q = p then 1 else 0) a) (cl (fun q => if q = p then 1 else 0) b) = if a = p.2 ∧ b = p.2 then 1 else 0 := by
            obtain ⟨i, c⟩ := p
            unfold dot cl; simp only [Prod.mk.injEq]
            rw [sum_eq_single i (fun k _ hk => by simp [hk]) (fun w => absurd (mem_univ _) w)]
            by_cases a3 : a = c <;> by_cases a4 : b = c <;> simp [a3, a4]
          rw [uu_eq]; simp only [r]
          obtain ⟨i, c⟩ := p
          fin_cases c <;> simp
        have s1 : ss (fun q => if q = p then 1 else 0) = 1 := by unfold ss; simp
        rw [h, u0, s1]; ring
      rw [← this]; unfold quart
      have (w : V) : H (K θ) (fun q => if q = p then 1 else 0) w = K θ p w := by
        rw [H_apply]; simp only [ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
      rw [this, this]
    have a1 : quart (K θ) v (pt 1 p) = ‖o (o v) + (K θ p (o v) + o (K θ p v)) + K θ p (K θ p v)‖ ^ 2 := by
      unfold quart; rw [H_pt, H_pt, one_smul, one_smul, map_add, map_add]; congr 2; abel
    have a2 : quart (K θ) v (pt (-1) p) = ‖o (o v) - (K θ p (o v) + o (K θ p v)) + K θ p (K θ p v)‖ ^ 2 := by
      unfold quart; rw [H_pt, H_pt, neg_one_smul, neg_one_smul, map_add, map_add, map_neg, map_neg]; congr 2; abel
    rw [a1, a2, two_signs, h0, hp]
  have s := sum_congr rfl fun p (_ : p ∈ (univ : Finset (Fin 9 × Fin 3))) => e1 p
  have t := tau22 car sa hS hC (pt 0 (0, 0))
  have ho' (w : V) : H (K θ) (pt 0 (0, 0)) w = o w := by rw [H_pt, zero_smul, add_zero]
  have so : ss (pt 0 (0, 0)) = 1 := by rw [ss_pt]; simp
  simp only [ho', so] at t
  have n := norm11 car sa hS hC (pt 0 (0, 0))
  rw [ho', so] at n
  have r : ∑ p, rp (o (o v)) (K θ p (K θ p v)) = 1440 * (160 / 3 * ‖v‖ ^ 2 * 1) := by
    rw [← rp_sum_right, K2v car sa hS hC, rp_smul_right, rp_sym (K_sym sa _), rp_self, n]
  have l1 : ∑ p, (ss (pt 1 p) ^ 2 + ss (pt (-1) p) ^ 2) = 224 := by
    simp only [ss_pt]
    rw [← add_sum_erase _ _ (mem_univ ((8, 0) : Fin 9 × Fin 3)), sum_congr rfl fun p hp => by
      rw [ite_eq_right (ne_of_mem_erase hp), ite_eq_right (ne_of_mem_erase hp)], sum_const, card_erase_of_mem (mem_univ _), card_univ]
    simp; norm_num
  have l2 : ∑ p, (uu (pt 1 p) + uu (pt (-1) p)) = 32 := by
    have c : ∀ p : Fin 9 × Fin 3, uu (pt 1 p) + uu (pt (-1) p) = ((if p.1 ≠ 8 ∧ p.2 ≠ 0 then 2 else 0 : ℕ) : ℝ) := fun p => by
      rw [uu_pt, uu_pt]; split_ifs <;> norm_num
    rw [sum_congr rfl fun p _ => c p, ← Nat.cast_sum]
    exact congrArg Nat.cast (by decide : ∑ p : Fin 9 × Fin 3, (if p.1 ≠ 8 ∧ p.2 ≠ 0 then 2 else 0) = 32)
  have l : ∑ p, (quart (K θ) v (pt 1 p) + quart (K θ) v (pt (-1) p)) = 224 * α + 32 * β := by
    have lp (p) : quart (K θ) v (pt 1 p) + quart (K θ) v (pt (-1) p) = α * (ss (pt 1 p) ^ 2 + ss (pt (-1) p) ^ 2) + β * (uu (pt 1 p) + uu (pt (-1) p)) := by
      rw [h, h]; ring
    simp only [lp, sum_add_distrib (f := fun p => α * _), ← mul_sum]; rw [l1, l2]; ring
  rw [l] at s
  simp only [sum_add_distrib, ← mul_sum] at s
  rw [t, r, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul] at s
  push_cast at s
  linarith

/-- **The Ward identity on the field.** -/
theorem ward_field (x : Pt) : ∑ p, x p • ∑ q, Bpq θ p q (K θ q v) = (-16 : ℝ) • H (K θ) x v := by
  rw [H_apply, smul_sum]; refine sum_congr rfl fun p _ => ?_
  rw [ward_v car hS hC, smul_comm (-16 : ℝ), ← Complex.coe_smul (-16 : ℝ)]; norm_num

#print axioms quart_value
#print axioms tau22
#print axioms tau13
#print axioms ward_field

end
end FCP.FieldForms
