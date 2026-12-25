import Mathlib

/-! LOCAL CANDIDATE, not qualified. The ground state of the fermions in the valley, as an exponential of pairs of creation operators.

Sixteen times three Majorana operators `θ β A`, a pairing `par` of the labels with signs `t`, a vector `vac` killed by `θ β A + i t_β θ (par β) A`, and a second pairing `col` with signs
`s` that anticommutes with the first. For a real vector `q` put `X q = -(i/2) Σ_β s_β q · (P_β × P_(col β))` with `P_β = (θ_β - i t_β θ_(par β))/2`. Then for `|q| = 1` and `m ⟂ q`

  `(i m·θ_β - s_β (q × m)·θ_(col β)) exp(X q) vac = 0`,

the condition for the lowest state in the valley direction `q`. Also `⟨vac, exp(X q) vac⟩ = ⟨vac, vac⟩`, so this vector is never zero. Algebra in a Banach algebra; no matrices of size `2^24`. -/
set_option autoImplicit false

namespace FCP.ValleyAlgebra
noncomputable section
open Complex

section Exp
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

theorem pow_shift {D X Z : 𝔸} (h : D * X = X * D + Z) (hZ : Commute X Z) (n : ℕ) : D * X ^ (n + 1) = X ^ (n + 1) * D + ((n + 1 : ℕ) : ℂ) • (X ^ n * Z) := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    rw [pow_succ X (n + 1), ← mul_assoc, ih, add_mul, mul_assoc, h, mul_add, smul_mul_assoc, mul_assoc _ Z, ← hZ.eq, ← mul_assoc (X ^ n), ← pow_succ, ← mul_assoc, ← pow_succ]
    push_cast; module

/-- Moving an operator through an exponential. -/
theorem exp_shift [CompleteSpace 𝔸] {D X Z : 𝔸} (h : D * X = X * D + Z) (hZ : Commute X Z) : D * NormedSpace.exp X = NormedSpace.exp X * (D + Z) := by
  have e : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n) (NormedSpace.exp X) := NormedSpace.exp_series_hasSum_exp' X
  have h1 := e.mul_left D
  have h2 := (e.mul_right D)
  have h3 := (e.mul_right Z)
  have h4 : HasSum (fun n : ℕ => D * (((n.factorial : ℂ)⁻¹) • X ^ n) - (((n.factorial : ℂ)⁻¹) • X ^ n) * D) (NormedSpace.exp X * Z) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, mul_one, one_mul, sub_self, sub_zero]
    refine h3.congr_fun fun n => ?_
    rw [mul_smul_comm, pow_shift h hZ, smul_mul_assoc, smul_mul_assoc, smul_add, add_sub_cancel_left, smul_smul, Nat.factorial_succ]
    congr 1
    push_cast
    have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
  have h5 := h1.unique ((h4.add h2).congr_fun fun n => by rw [sub_add_cancel])
  rw [h5, mul_add, add_comm]
end Exp

section Fermions
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- Partner in the complex structure, its sign, and the pairing by the gamma matrix of axis 1 with its sign. -/
def par : Fin 16 → Fin 16 := ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14]
def tsgn : Fin 16 → ℤ := ![1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1]
def cl : Fin 16 → Fin 16 := ![11, 10, 9, 8, 15, 14, 13, 12, 3, 2, 1, 0, 7, 6, 5, 4]
def sg : Fin 16 → ℤ := ![1, 1, -1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, -1, 1, 1]

theorem par_par (b : Fin 16) : par (par b) = b := by revert b; decide
theorem cl_cl (b : Fin 16) : cl (cl b) = b := by revert b; decide
theorem par_ne (b : Fin 16) : par b ≠ b := by revert b; decide
theorem cl_par (b : Fin 16) : cl (par b) = par (cl b) := by revert b; decide
theorem sg_cl (b : Fin 16) : sg (cl b) = sg b := by revert b; decide
theorem tsgn_par (b : Fin 16) : tsgn (par b) = -tsgn b := by revert b; decide
theorem tsgn_sq (b : Fin 16) : tsgn b * tsgn b = 1 := by revert b; decide
theorem sg_sq (b : Fin 16) : sg b * sg b = 1 := by revert b; decide
theorem sign_rel (b : Fin 16) : tsgn b * tsgn (cl b) * sg (par b) = -sg b := by revert b; decide

/-- Majorana relations. -/
def CAR (θ : Fin 16 → Fin 3 → 𝔸) : Prop := ∀ a b A B, θ a A * θ b B + θ b B * θ a A = if a = b ∧ A = B then 1 else 0

variable (θ : Fin 16 → Fin 3 → 𝔸)

def plus (b : Fin 16) (A : Fin 3) : 𝔸 := (1 / 2 : ℂ) • (θ b A - (I * (tsgn b : ℂ)) • θ (par b) A)
def minus (b : Fin 16) (A : Fin 3) : 𝔸 := (1 / 2 : ℂ) • (θ b A + (I * (tsgn b : ℂ)) • θ (par b) A)

theorem plus_add_minus (b : Fin 16) (A : Fin 3) : θ b A = plus θ b A + minus θ b A := by
  unfold plus minus; module

theorem tc (b : Fin 16) : (tsgn b : ℂ) * (tsgn b : ℂ) = 1 := by exact_mod_cast tsgn_sq b
theorem sc (b : Fin 16) : (sg b : ℂ) * (sg b : ℂ) = 1 := by exact_mod_cast sg_sq b

theorem plus_par (b : Fin 16) (A : Fin 3) : plus θ (par b) A = (I * (tsgn b : ℂ)) • plus θ b A := by
  unfold plus
  rw [par_par, tsgn_par]
  push_cast
  match_scalars
  · linear_combination (tsgn b : ℂ) * tsgn b / 2 * I_mul_I - tc b / 2
  · ring

variable {θ}

/-- `{minus, plus}`. -/
theorem minus_plus (h : CAR θ) (a b : Fin 16) (A B : Fin 3) : minus θ a A * plus θ b B + plus θ b B * minus θ a A =
    (if A = B then ((if b = a then (1 / 2 : ℂ) else 0) + (if b = par a then I * (tsgn a : ℂ) / 2 else 0)) else 0) • (1 : 𝔸) := by
  have e : minus θ a A * plus θ b B + plus θ b B * minus θ a A = (1 / 4 : ℂ) • ((θ a A * θ b B + θ b B * θ a A) + (I * (tsgn a : ℂ)) • (θ (par a) A * θ b B + θ b B * θ (par a) A) -
      (I * (tsgn b : ℂ)) • (θ a A * θ (par b) B + θ (par b) B * θ a A) - ((I * (tsgn a : ℂ)) * (I * (tsgn b : ℂ))) • (θ (par a) A * θ (par b) B + θ (par b) B * θ (par a) A)) := by
    unfold minus plus
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub]
    module
  rw [e, h, h, h, h]
  have p1 : (par a = par b) ↔ (b = a) := ⟨fun h1 => by rw [← par_par b, ← h1, par_par], fun h1 => by rw [h1]⟩
  have p2 : (a = par b) ↔ (b = par a) := ⟨fun h1 => by rw [h1, par_par], fun h1 => by rw [h1, par_par]⟩
  have p3 : (a = b) ↔ (b = a) := eq_comm
  have p4 : (par a = b) ↔ (b = par a) := eq_comm
  simp only [p1, p2, p3, p4]
  by_cases hA : A = B
  · by_cases h1 : b = a
    · have h2 : ¬ b = par a := by rw [h1]; exact (par_ne a).symm
      rw [ite_eq_left (c := b = a ∧ A = B) ⟨h1, hA⟩, ite_eq_right (c := b = par a ∧ A = B) fun h3 => h2 h3.1, ite_eq_left hA, ite_eq_left h1, ite_eq_right h2, h1]
      match_scalars
      linear_combination -((tsgn a : ℂ) * tsgn a / 4) * I_mul_I + tc a / 4
    · by_cases h2 : b = par a
      · rw [ite_eq_right (c := b = a ∧ A = B) fun h3 => h1 h3.1, ite_eq_left (c := b = par a ∧ A = B) ⟨h2, hA⟩, ite_eq_left hA, ite_eq_right h1, ite_eq_left h2, h2, tsgn_par]
        match_scalars
        ring
      · rw [ite_eq_right (c := b = a ∧ A = B) fun h3 => h1 h3.1, ite_eq_right (c := b = par a ∧ A = B) fun h3 => h2 h3.1, ite_eq_left hA, ite_eq_right h1, ite_eq_right h2]
        match_scalars
        ring
  · rw [ite_eq_right (c := b = a ∧ A = B) fun h3 => hA h3.2, ite_eq_right (c := b = par a ∧ A = B) fun h3 => hA h3.2, ite_eq_right hA]
    match_scalars
    ring

theorem plus_plus (h : CAR θ) (a b : Fin 16) (A B : Fin 3) : plus θ a A * plus θ b B + plus θ b B * plus θ a A = 0 := by
  have e : plus θ a A * plus θ b B + plus θ b B * plus θ a A = (1 / 4 : ℂ) • ((θ a A * θ b B + θ b B * θ a A) - (I * (tsgn a : ℂ)) • (θ (par a) A * θ b B + θ b B * θ (par a) A) -
      (I * (tsgn b : ℂ)) • (θ a A * θ (par b) B + θ (par b) B * θ a A) + ((I * (tsgn a : ℂ)) * (I * (tsgn b : ℂ))) • (θ (par a) A * θ (par b) B + θ (par b) B * θ (par a) A)) := by
    unfold plus
    simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub]
    module
  rw [e, h, h, h, h]
  have p1 : (par a = par b) ↔ (b = a) := ⟨fun h1 => by rw [← par_par b, ← h1, par_par], fun h1 => by rw [h1]⟩
  have p2 : (a = par b) ↔ (b = par a) := ⟨fun h1 => by rw [h1, par_par], fun h1 => by rw [h1, par_par]⟩
  have p3 : (a = b) ↔ (b = a) := eq_comm
  have p4 : (par a = b) ↔ (b = par a) := eq_comm
  simp only [p1, p2, p3, p4]
  by_cases hA : A = B
  · by_cases h1 : b = a
    · have h2 : ¬ b = par a := by rw [h1]; exact (par_ne a).symm
      rw [ite_eq_left (c := b = a ∧ A = B) ⟨h1, hA⟩, ite_eq_right (c := b = par a ∧ A = B) fun h3 => h2 h3.1, h1]
      match_scalars
      linear_combination ((tsgn a : ℂ) * tsgn a / 4) * I_mul_I - tc a / 4
    · by_cases h2 : b = par a
      · rw [ite_eq_right (c := b = a ∧ A = B) fun h3 => h1 h3.1, ite_eq_left (c := b = par a ∧ A = B) ⟨h2, hA⟩, h2, tsgn_par]
        match_scalars
        ring
      · rw [ite_eq_right (c := b = a ∧ A = B) fun h3 => h1 h3.1, ite_eq_right (c := b = par a ∧ A = B) fun h3 => h2 h3.1]
        match_scalars
  · rw [ite_eq_right (c := b = a ∧ A = B) fun h3 => hA h3.2, ite_eq_right (c := b = par a ∧ A = B) fun h3 => hA h3.2]
    match_scalars

variable (θ)
/-- The colour components of `Σ_β s_β P_β ⊗ P_(col β)`. -/
def W (B C : Fin 3) : 𝔸 := ∑ b, (sg b : ℂ) • (plus θ b B * plus θ (cl b) C)
variable {θ}

theorem sum_first (a : Fin 16) (f : Fin 16 → 𝔸) (hf : ∀ b, f (par b) = (I * (tsgn b : ℂ)) • f b) :
    ∑ b, ((sg b : ℂ) * ((if b = a then (1 / 2 : ℂ) else 0) + (if b = par a then I * (tsgn a : ℂ) / 2 else 0))) • f (cl b) = (sg a : ℂ) • f (cl a) := by
  simp only [mul_add, add_smul, Finset.sum_add_distrib, mul_ite, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [cl_par, hf, smul_smul]
  have h1 : (sg (par a) : ℂ) * (tsgn a : ℂ) * (tsgn (cl a) : ℂ) = -(sg a : ℂ) := by
    have h2 := sign_rel a
    have h3 : ((tsgn a * tsgn (cl a) * sg (par a) : ℤ) : ℂ) = ((-sg a : ℤ) : ℂ) := by rw [h2]
    push_cast at h3; linear_combination h3
  rw [← add_smul]
  congr 1
  linear_combination (sg (par a) : ℂ) * tsgn a * tsgn (cl a) / 2 * I_mul_I - h1 / 2

/-- The commutator with an annihilation operator. -/
theorem minus_W (h : CAR θ) (a : Fin 16) (A B C : Fin 3) : minus θ a A * W θ B C = W θ B C * minus θ a A +
    (sg a : ℂ) • ((if A = B then plus θ (cl a) C else 0) - (if A = C then plus θ (cl a) B else 0)) := by
  have e : ∀ b, minus θ a A * (plus θ b B * plus θ (cl b) C) = (plus θ b B * plus θ (cl b) C) * minus θ a A +
      ((if A = B then ((if b = a then (1 / 2 : ℂ) else 0) + (if b = par a then I * (tsgn a : ℂ) / 2 else 0)) else 0) • plus θ (cl b) C -
       (if A = C then ((if cl b = a then (1 / 2 : ℂ) else 0) + (if cl b = par a then I * (tsgn a : ℂ) / 2 else 0)) else 0) • plus θ b B) := fun b => by
    have h1 := minus_plus h a b A B
    have h2 := minus_plus h a (cl b) A C
    have h3 : minus θ a A * (plus θ b B * plus θ (cl b) C) = (plus θ b B * plus θ (cl b) C) * minus θ a A +
        ((minus θ a A * plus θ b B + plus θ b B * minus θ a A) * plus θ (cl b) C - plus θ b B * (minus θ a A * plus θ (cl b) C + plus θ (cl b) C * minus θ a A)) := by noncomm_ring
    rw [h3, h1, h2, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  unfold W
  rw [Finset.mul_sum, Finset.sum_mul]
  simp only [mul_smul_comm, e, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_mul_assoc]
  congr 1
  congr 1
  · by_cases hA : A = B
    · simp only [ite_eq_left hA, smul_smul]
      exact sum_first a (fun b => plus θ b C) fun b => plus_par θ b C
    · simp only [ite_eq_right hA, zero_smul, smul_zero, Finset.sum_const_zero]
  · by_cases hA : A = C
    · simp only [ite_eq_left hA, smul_smul]
      rw [← sum_first a (fun b => plus θ b B) fun b => plus_par θ b B]
      refine Finset.sum_nbij' cl cl (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) (fun b _ => cl_cl b) (fun b _ => cl_cl b) fun b _ => ?_
      rw [cl_cl, sg_cl]
    · simp only [ite_eq_right hA, zero_smul, smul_zero, Finset.sum_const_zero]

theorem plus_W (h : CAR θ) (a : Fin 16) (A B C : Fin 3) : Commute (plus θ a A) (W θ B C) := by
  unfold W
  refine Commute.sum_right _ _ _ fun b _ => Commute.smul_right ?_ _
  have h1 := plus_plus h a b A B
  have h2 := plus_plus h a (cl b) A C
  have h3 : plus θ a A * (plus θ b B * plus θ (cl b) C) = (plus θ b B * plus θ (cl b) C) * plus θ a A +
      ((plus θ a A * plus θ b B + plus θ b B * plus θ a A) * plus θ (cl b) C - plus θ b B * (plus θ a A * plus θ (cl b) C + plus θ (cl b) C * plus θ a A)) := by noncomm_ring
  rw [h1, h2, zero_mul, mul_zero, sub_zero, add_zero] at h3
  exact h3

/-- Cross product with the coordinate vectors, written out. -/
def cr (q m : Fin 3 → ℝ) : Fin 3 → ℝ := ![q 1 * m 2 - q 2 * m 1, q 2 * m 0 - q 0 * m 2, q 0 * m 1 - q 1 * m 0]

variable (θ)
/-- `-(i/2) Σ_β s_β q · (P_β × P_(col β))`. -/
def X (q : Fin 3 → ℝ) : 𝔸 := (-(I / 2)) • ((q 0 : ℂ) • (W θ 1 2 - W θ 2 1) + (q 1 : ℂ) • (W θ 2 0 - W θ 0 2) + (q 2 : ℂ) • (W θ 0 1 - W θ 1 0))

/-- `m · θ_β` for a family of operators. -/
def dot (T : Fin 3 → 𝔸) (m : Fin 3 → ℝ) : 𝔸 := (m 0 : ℂ) • T 0 + (m 1 : ℂ) • T 1 + (m 2 : ℂ) • T 2

/-- The operator of the valley condition. -/
def cond (T : Fin 16 → Fin 3 → 𝔸) (b : Fin 16) (q m : Fin 3 → ℝ) : 𝔸 := I • dot (T b) m - (sg b : ℂ) • dot (T (cl b)) (cr q m)
variable {θ}

theorem dot_add (S T : Fin 3 → 𝔸) (m : Fin 3 → ℝ) : dot (fun A => S A + T A) m = dot S m + dot T m := by unfold dot; module

theorem cond_split (b : Fin 16) (q m : Fin 3 → ℝ) : cond θ b q m = cond (plus θ) b q m + cond (minus θ) b q m := by
  have h1 : ∀ b, θ b = fun A => plus θ b A + minus θ b A := fun b => funext fun A => plus_add_minus θ b A
  unfold cond
  rw [h1 b, h1 (cl b), dot_add, dot_add]
  module

theorem minus_X (h : CAR θ) (a : Fin 16) (m q : Fin 3 → ℝ) : dot (minus θ a) m * X θ q = X θ q * dot (minus θ a) m + (-(I * (sg a : ℂ))) • dot (plus θ (cl a)) (cr q m) := by
  unfold dot X cr
  simp only [mul_smul_comm, smul_mul_assoc, add_mul, mul_add, sub_mul, mul_sub, minus_W h]
  simp only [show ((0 : Fin 3) = 1) = False by decide, show ((0 : Fin 3) = 2) = False by decide, show ((1 : Fin 3) = 0) = False by decide, show ((1 : Fin 3) = 2) = False by decide,
    show ((2 : Fin 3) = 0) = False by decide, show ((2 : Fin 3) = 1) = False by decide, ite_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  match_scalars <;> ring

theorem plus_X (h : CAR θ) (a : Fin 16) (m q : Fin 3 → ℝ) : Commute (X θ q) (dot (plus θ a) m) := by
  have h1 : ∀ A, Commute (X θ q) (plus θ a A) := fun A => by
    have h2 := fun B C => (plus_W h a A B C).symm
    unfold X
    exact Commute.smul_left (((((h2 1 2).sub_left (h2 2 1)).smul_left _).add_left (((h2 2 0).sub_left (h2 0 2)).smul_left _)).add_left (((h2 0 1).sub_left (h2 1 0)).smul_left _)) _
  unfold dot
  exact (((h1 0).smul_right _).add_right ((h1 1).smul_right _)).add_right ((h1 2).smul_right _)

theorem cr_cr {q m : Fin 3 → ℝ} (hq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1) (hm : q 0 * m 0 + q 1 * m 1 + q 2 * m 2 = 0) : cr q (cr q m) = fun A => -m A := by
  funext A
  fin_cases A
  · change q 1 * (q 0 * m 1 - q 1 * m 0) - q 2 * (q 2 * m 0 - q 0 * m 2) = -m 0
    linear_combination q 0 * hm - m 0 * hq
  · change q 2 * (q 1 * m 2 - q 2 * m 1) - q 0 * (q 0 * m 1 - q 1 * m 0) = -m 1
    linear_combination q 1 * hm - m 1 * hq
  · change q 0 * (q 2 * m 0 - q 0 * m 2) - q 1 * (q 1 * m 2 - q 2 * m 1) = -m 2
    linear_combination q 2 * hm - m 2 * hq

theorem dot_neg (T : Fin 3 → 𝔸) (m : Fin 3 → ℝ) : dot T (fun A => -m A) = -dot T m := by unfold dot; push_cast; module

/-- **The valley condition**: the operator passes through the exponential and only its annihilation part is left. -/
theorem cond_exp [CompleteSpace 𝔸] (h : CAR θ) (b : Fin 16) {q m : Fin 3 → ℝ} (hq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1) (hm : q 0 * m 0 + q 1 * m 1 + q 2 * m 2 = 0) :
    cond θ b q m * NormedSpace.exp (X θ q) = NormedSpace.exp (X θ q) * cond (minus θ) b q m := by
  have h1 : cond θ b q m * X θ q = X θ q * cond θ b q m + -cond (plus θ) b q m := by
    have c1 : cond (plus θ) b q m * X θ q = X θ q * cond (plus θ) b q m := by
      unfold cond
      exact (((plus_X h b m q).smul_right I).sub_right ((plus_X h (cl b) (cr q m) q).smul_right _)).eq.symm
    have c2 : cond (minus θ) b q m * X θ q = X θ q * cond (minus θ) b q m + -cond (plus θ) b q m := by
      unfold cond
      rw [sub_mul, smul_mul_assoc, smul_mul_assoc, minus_X h, minus_X h, cl_cl, sg_cl, cr_cr hq hm, dot_neg, mul_sub, mul_smul_comm, mul_smul_comm]
      have e1 : I * -(I * (sg b : ℂ)) = (sg b : ℂ) := by linear_combination (-(sg b : ℂ)) * I_mul_I
      have e2 : (sg b : ℂ) * -(I * (sg b : ℂ)) = -I := by linear_combination (-I) * sc b
      rw [smul_add, smul_add, smul_smul, smul_smul, e1, e2]
      module
    rw [cond_split, add_mul, c1, c2, mul_add]; abel
  have h2 : Commute (X θ q) (-cond (plus θ) b q m) := by
    unfold cond
    exact (((plus_X h b m q).smul_right I).sub_right ((plus_X h (cl b) (cr q m) q).smul_right _)).neg_right
  rw [exp_shift h1 h2, cond_split, add_right_comm, add_neg_cancel, zero_add]

/-- The operator `q · θ_β` anticommutes with the condition when `m ⟂ q`. -/
theorem dot_dot (h : CAR θ) (a b : Fin 16) (m q : Fin 3 → ℝ) : dot (θ a) m * dot (θ b) q + dot (θ b) q * dot (θ a) m =
    (if a = b then ((m 0 * q 0 + m 1 * q 1 + m 2 * q 2 : ℝ) : ℂ) else 0) • (1 : 𝔸) := by
  have e : dot (θ a) m * dot (θ b) q + dot (θ b) q * dot (θ a) m = ∑ A, ∑ B, ((m A : ℂ) * (q B : ℂ)) • (θ a A * θ b B + θ b B * θ a A) := by
    unfold dot
    simp only [Fin.sum_univ_three, mul_smul_comm, smul_mul_assoc, add_mul, mul_add]
    module
  have h' : ∀ a b A B, θ a A * θ b B + θ b B * θ a A = if a = b ∧ A = B then (1 : 𝔸) else 0 := h
  rw [e]
  simp only [h']
  by_cases hab : a = b
  · simp only [hab, true_and, ite_true, Fin.sum_univ_three, smul_ite, smul_zero]
    simp only [show ((0 : Fin 3) = 1) = False by decide, show ((0 : Fin 3) = 2) = False by decide, show ((1 : Fin 3) = 0) = False by decide, show ((1 : Fin 3) = 2) = False by decide,
      show ((2 : Fin 3) = 0) = False by decide, show ((2 : Fin 3) = 1) = False by decide, ite_false]
    push_cast; module
  · simp only [hab, false_and, ite_false, smul_zero, Finset.sum_const_zero, zero_smul]

theorem cond_dot (h : CAR θ) (a b : Fin 16) {q m : Fin 3 → ℝ} (hm : q 0 * m 0 + q 1 * m 1 + q 2 * m 2 = 0) : cond θ b q m * dot (θ a) q = -(dot (θ a) q * cond θ b q m) := by
  have h1 := dot_dot h b a m q
  have h2 := dot_dot h (cl b) a (cr q m) q
  have e1 : m 0 * q 0 + m 1 * q 1 + m 2 * q 2 = 0 := by linear_combination hm
  have e2 : cr q m 0 * q 0 + cr q m 1 * q 1 + cr q m 2 * q 2 = 0 := by
    change (q 1 * m 2 - q 2 * m 1) * q 0 + (q 2 * m 0 - q 0 * m 2) * q 1 + (q 0 * m 1 - q 1 * m 0) * q 2 = 0
    ring
  rw [e1, Complex.ofReal_zero, ite_self, zero_smul] at h1
  rw [e2, Complex.ofReal_zero, ite_self, zero_smul] at h2
  rw [eq_neg_iff_add_eq_zero]
  unfold cond
  have e : (I • dot (θ b) m - (sg b : ℂ) • dot (θ (cl b)) (cr q m)) * dot (θ a) q + dot (θ a) q * (I • dot (θ b) m - (sg b : ℂ) • dot (θ (cl b)) (cr q m)) =
      I • (dot (θ b) m * dot (θ a) q + dot (θ a) q * dot (θ b) m) - (sg b : ℂ) • (dot (θ (cl b)) (cr q m) * dot (θ a) q + dot (θ a) q * dot (θ (cl b)) (cr q m)) := by
    simp only [mul_smul_comm, smul_mul_assoc, sub_mul, mul_sub]; module
  rw [e, h1, h2, smul_zero, smul_zero, sub_zero]

theorem dot_sq (h : CAR θ) (a : Fin 16) {q : Fin 3 → ℝ} (hq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1) : dot (θ a) q * dot (θ a) q = (1 / 2 : ℂ) • (1 : 𝔸) := by
  have h1 := dot_dot h a a q q
  rw [ite_eq_left rfl, show q 0 * q 0 + q 1 * q 1 + q 2 * q 2 = 1 by linear_combination hq, Complex.ofReal_one, one_smul] at h1
  have h2 : (2 : ℂ) • (dot (θ a) q * dot (θ a) q) = 1 := by rw [two_smul]; exact h1
  rw [← h2, smul_smul]; norm_num
end Fermions

#print axioms cond_exp
#print axioms cond_dot
#print axioms dot_sq
end
end FCP.ValleyAlgebra
