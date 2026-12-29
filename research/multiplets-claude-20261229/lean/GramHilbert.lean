import GramAlgebra

/-! LOCAL CANDIDATE, not qualified. The Hilbert-space part, for any complex inner product space.

* `vacuum`: if `Σ_s i√2 ε_s θ¹_s θ²_s v = −(|n|/√2) v` (the lowest value), then `i θ¹_s v = ε_s θ²_s v` for every `s`.
* `vacuum_pair`: then `quad θ¹ A v + quad θ² A v = 0` for every skew `A` with `ε A ε = A`.
* `gram`: 28 vectors `v_ij` moved among each other by skew-adjoint operators, as bivectors are by `so(8)`, have the Gram matrix `c (δδ − δδ)`.
* `contraction`: `‖Σ a_i b_j v_ij‖² = c (|a|²|b|² − |⟨a,b⟩|²)`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace FCP.GramHilbert
noncomputable section
open Matrix Finset Complex FCP.MixedAlgebra FCP.GramAlgebra
variable {n H : Type*} [Fintype n] [DecidableEq n] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- Real entries. -/
def IsReal (A : Matrix n n ℂ) : Prop := ∀ a b, (starRingEnd ℂ) (A a b) = A a b

theorem nsq (x : H) : ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫ := by rw [inner_self_eq_norm_sq_to_K, ofReal_pow]; rfl

/-! ### Adjoints of quadratic expressions. -/

theorem quad_skewAdjoint {c : n → H →L[ℂ] H} (hs : ∀ s x y, ⟪c s x, y⟫ = ⟪x, c s y⟫) {A : Matrix n n ℂ} (hA : Aᵀ = -A) (hr : IsReal A) (x y : H) : ⟪quad c A x, y⟫ = -⟪x, quad c A y⟫ := by
  have a : ∀ i j, A i j = -A j i := fun i j => congrFun (congrFun hA j) i
  simp only [quad, _root_.sum_apply, _root_.smul_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hr _ _]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  change A j i * ⟪c j (c i x), y⟫ = -(A i j * ⟪x, c i (c j y)⟫)
  rw [hs, hs, a j i, neg_mul]

theorem norm_sq_of_square {T : H →L[ℂ] H} (hT : ∀ x y, ⟪T x, y⟫ = -⟪x, T y⟫) (v : H) : ((‖T v‖ ^ 2 : ℝ) : ℂ) = -⟪v, (T * T) v⟫ := by
  rw [nsq, hT]; rfl

/-! ### The lowest vector. -/
section Vacuum
variable {p q : n → H →L[ℂ] H} (hp : ∀ s, p s * p s = (1 / 2 : ℂ) • 1) (hq : ∀ s, q s * q s = (1 / 2 : ℂ) • 1) (hpq : ∀ s, q s * p s = -(p s * q s))
  (sp : ∀ s x y, ⟪p s x, y⟫ = ⟪x, p s y⟫) (sq : ∀ s x y, ⟪q s x, y⟫ = ⟪x, q s y⟫) {ε : n → ℝ} (hε : ∀ s, ε s * ε s = 1)
include hp hq hpq sp sq hε

/-- `‖(i p_s − ε_s q_s) v‖² = ‖v‖² + 2i ε_s ⟨v, p_s q_s v⟩`. -/
theorem defect (s : n) (v : H) : ((‖I • p s v - (ε s : ℂ) • q s v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫ + 2 * I * (ε s : ℂ) * ⟪v, p s (q s v)⟫ := by
  have e1 : ⟪p s v, p s v⟫ = (1 / 2 : ℂ) * ⟪v, v⟫ := by
    rw [sp]; change ⟪v, (p s * p s) v⟫ = _; rw [hp, _root_.smul_apply, inner_smul_right]; rfl
  have e2 : ⟪q s v, q s v⟫ = (1 / 2 : ℂ) * ⟪v, v⟫ := by
    rw [sq]; change ⟪v, (q s * q s) v⟫ = _; rw [hq, _root_.smul_apply, inner_smul_right]; rfl
  have e3 : ⟪p s v, q s v⟫ = ⟪v, p s (q s v)⟫ := sp s _ _
  have e4 : ⟪q s v, p s v⟫ = -⟪v, p s (q s v)⟫ := by
    rw [sq]; change ⟪v, (q s * p s) v⟫ = _; rw [hpq]; exact inner_neg_right _ _
  have he : (ε s : ℂ) * (ε s : ℂ) = 1 := by rw [← ofReal_mul, hε, ofReal_one]
  rw [nsq]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_I, conj_ofReal, e1, e2, e3, e4]
  linear_combination (-(1 / 2 : ℂ) * ⟪v, v⟫) * I_mul_I + ((1 / 2 : ℂ) * ⟪v, v⟫) * he

/-- **The lowest vector is annihilated.** -/
theorem vacuum {v : H} (hv : ∑ s, (I * (Real.sqrt 2 : ℂ) * (ε s : ℂ)) • p s (q s v) = (-((Fintype.card n : ℝ) * (1 / Real.sqrt 2)) : ℝ) • v) (s : n) : I • p s v = (ε s : ℂ) • q s v := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h3 : (Real.sqrt 2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 := by
    rw [← ofReal_mul, mul_one_div_cancel (by positivity), ofReal_one]
  have hsum : ((∑ s, ‖I • p s v - (ε s : ℂ) • q s v‖ ^ 2 : ℝ) : ℂ) = 0 := by
    rw [ofReal_sum, sum_congr rfl fun s _ => defect hp hq hpq sp sq hε s v, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    have h := congrArg (fun u => (Real.sqrt 2 : ℂ) * ⟪v, u⟫) hv
    simp only [inner_sum, inner_smul_right, mul_sum] at h
    have e : ∑ s, 2 * I * (ε s : ℂ) * ⟪v, p s (q s v)⟫ = ∑ s, (Real.sqrt 2 : ℂ) * (I * (Real.sqrt 2 : ℂ) * (ε s : ℂ) * ⟪v, p s (q s v)⟫) := sum_congr rfl fun s _ => by linear_combination (-(I * (ε s : ℂ) * ⟪v, p s (q s v)⟫)) * h2
    rw [e, h, ← Complex.coe_smul, inner_smul_right, ofReal_neg, ofReal_mul, ofReal_natCast]
    linear_combination (-((Fintype.card n : ℂ) * ⟪v, v⟫)) * h3
  have h0 := (sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg _).mp (ofReal_eq_zero.mp hsum) s (mem_univ s)
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0))
end Vacuum

/-- For skew `A` with `ε A ε = A` the two colours cancel on the lowest vector. -/
theorem vacuum_pair {p q : n → H →L[ℂ] H} (hpq : ∀ s t, q s * p t = -(p t * q s)) {ε : n → ℝ} (hε : ∀ s, ε s * ε s = 1) {v : H} (hv : ∀ s, I • p s v = (ε s : ℂ) • q s v)
    {A : Matrix n n ℂ} (hA : Aᵀ = -A) (hc : ∀ s t, (ε s : ℂ) * A s t * (ε t : ℂ) = A s t) : quad p A v + quad q A v = 0 := by
  have a : ∀ i j, A i j = -A j i := fun i j => congrFun (congrFun hA j) i
  have he : ∀ s, (ε s : ℂ) * (ε s : ℂ) = 1 := fun s => by rw [← ofReal_mul, hε, ofReal_one]
  have hq : ∀ s, q s v = (I * (ε s : ℂ)) • p s v := fun s => by
    rw [mul_comm, mul_smul, hv, smul_smul, he, one_smul]
  have e : ∀ s t, q s (q t v) = ((ε s : ℂ) * (ε t : ℂ)) • p t (p s v) := fun s t => by
    have h1 : q s (p t v) = -(p t (q s v)) := congrArg (fun T : H →L[ℂ] H => T v) (hpq s t)
    rw [hq t, map_smul, h1, hq s, map_smul, ← neg_smul, smul_smul]
    congr 1; linear_combination (-(ε s : ℂ) * (ε t : ℂ)) * I_mul_I
  have h : quad q A v = -quad p A v := by
    simp only [quad, _root_.sum_apply, _root_.smul_apply, mul_apply_eq_comp, e, smul_smul]
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← neg_smul]; congr 1
    linear_combination ((ε s : ℂ) * (ε t : ℂ)) * a s t - hc s t
  rw [h, add_neg_cancel]

/-! ### The Gram matrix. -/
section Gram
variable {v : Fin 8 → Fin 8 → H} {K : Fin 8 → Fin 8 → H →L[ℂ] H}

theorem exists_spare (i j k l : Fin 8) : ∃ a : Fin 8, a ≠ i ∧ a ≠ j ∧ a ≠ k ∧ a ≠ l := by
  have h : ({i, j, k, l} : Finset (Fin 8)).card < (univ : Finset (Fin 8)).card := lt_of_le_of_lt (card_le_four) (by decide)
  obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card h
  simp only [mem_insert, mem_singleton, not_or] at ha
  exact ⟨a, ha⟩

variable (hv : ∀ i j, v i j = -v j i) (hK : ∀ i j, i ≠ j → ∀ x y, ⟪K i j x, y⟫ = -⟪x, K i j y⟫)
  (act : ∀ i j, i ≠ j → ∀ k l, K i j (v k l) = (4 : ℂ) • ((if k = j then v i l else 0) - (if k = i then v j l else 0) + (if l = j then v k i else 0) - (if l = i then v k j else 0)))
include hv

theorem diag_zero (i : Fin 8) : v i i = 0 := by
  have h : (2 : ℂ) • v i i = 0 := by rw [two_smul]; nth_rewrite 1 [hv i i]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

include hK act

/-- Replacing one index does not change the norm. -/
theorem step {i j k : Fin 8} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : ⟪v i k, v i k⟫ = ⟪v j k, v j k⟫ := by
  have a1 : K i j (v j k) = (4 : ℂ) • v i k := by
    rw [act i j hij, ite_eq_left rfl, ite_eq_right hij.symm, ite_eq_right hjk.symm, ite_eq_right hik.symm, sub_zero, add_zero, sub_zero]
  have a2 : K i j (v i k) = (-4 : ℂ) • v j k := by
    rw [act i j hij, ite_eq_right hij, ite_eq_left rfl, ite_eq_right hjk.symm, ite_eq_right hik.symm, zero_sub, add_zero, sub_zero, smul_neg, neg_smul]
  have h := hK i j hij (v j k) (v i k)
  rw [a1, a2, inner_smul_left, inner_smul_right] at h
  have c4 : (starRingEnd ℂ) (4 : ℂ) = 4 := map_ofNat _ 4
  rw [c4] at h
  linear_combination (1 / 4 : ℂ) * h

theorem equal {i j k l : Fin 8} (hij : i ≠ j) (hkl : k ≠ l) : ⟪v i j, v i j⟫ = ⟪v k l, v k l⟫ := by
  have flip : ∀ a b, ⟪v a b, v a b⟫ = ⟪v b a, v b a⟫ := fun a b => by rw [hv a b, inner_neg_left, inner_neg_right, neg_neg]
  have first : ∀ {a b c : Fin 8}, a ≠ c → b ≠ c → ⟪v a c, v a c⟫ = ⟪v b c, v b c⟫ := fun {a b c} h1 h2 => by
    by_cases h : a = b
    · rw [h]
    · exact step hv hK act h h1 h2
  obtain ⟨a, a1, a2, -, a4⟩ := exists_spare i j k l
  exact (first hij a2).trans ((flip a j).trans ((first a2.symm a4.symm).trans ((flip l a).trans (first a4 hkl))))

theorem orth {i j k l : Fin 8} (hkl : k ≠ l) (li : l ≠ i) (lj : l ≠ j) : ⟪v i j, v k l⟫ = 0 := by
  obtain ⟨a, a1, a2, a3, a4⟩ := exists_spare i j k l
  have b1 : K l a (v i j) = 0 := by
    rw [act l a a4.symm, ite_eq_right a1.symm, ite_eq_right li.symm, ite_eq_right a2.symm, ite_eq_right lj.symm, sub_zero, add_zero, sub_zero, smul_zero]
  have b2 : K l a (v k a) = (4 : ℂ) • v k l := by
    rw [act l a a4.symm, ite_eq_right a3.symm, ite_eq_right hkl, ite_eq_left rfl, ite_eq_right a4, sub_zero, sub_self, zero_add]
  have h := hK l a a4.symm (v i j) (v k a)
  rw [b1, b2, inner_zero_left, inner_smul_right] at h
  linear_combination (1 / 4 : ℂ) * h

/-- **The Gram matrix of the 28 vectors.** -/
theorem gram (i j k l : Fin 8) : ⟪v i j, v k l⟫ = ⟪v 0 1, v 0 1⟫ * ((if i = k then 1 else 0) * (if j = l then 1 else 0) - (if i = l then 1 else 0) * (if j = k then 1 else 0)) := by
  by_cases hij : i = j
  · subst hij; rw [diag_zero hv, inner_zero_left, mul_comm (if i = l then (1 : ℂ) else 0), sub_self, mul_zero]
  by_cases hkl : k = l
  · subst hkl; rw [diag_zero hv, inner_zero_right, sub_self, mul_zero]
  by_cases li : l = i
  · subst li
    by_cases kj : k = j
    · subst kj
      rw [ite_eq_right (Ne.symm hkl), ite_eq_left rfl, ite_eq_left rfl, zero_mul, zero_sub, one_mul, hv k l, inner_neg_right, equal hv hK act hij (show (0 : Fin 8) ≠ 1 by decide)]; ring
    · rw [hv k l, inner_neg_right, orth hv hK act (Ne.symm hkl) hkl kj, ite_eq_right (Ne.symm hkl), ite_eq_right (Ne.symm kj)]; ring
  by_cases lj : l = j
  · subst lj
    by_cases ki : k = i
    · subst ki; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hij, equal hv hK act hij (show (0 : Fin 8) ≠ 1 by decide)]; ring
    · rw [hv k l, inner_neg_right, orth hv hK act (Ne.symm hkl) ki hkl, ite_eq_right (Ne.symm ki), ite_eq_right (Ne.symm li)]; ring
  · rw [orth hv hK act hkl li lj, ite_eq_right (Ne.symm lj), ite_eq_right (Ne.symm li)]; ring
end Gram

theorem pick (f : Fin 8 → Fin 8 → ℂ) (i j : Fin 8) : ∑ k, ∑ l, f k l * ((if i = k then 1 else 0) * (if j = l then 1 else 0)) = f i j := by
  rw [sum_eq_single i (fun k _ hk => sum_eq_zero fun l _ => by rw [ite_eq_right (Ne.symm hk), zero_mul, mul_zero]) (fun h => absurd (mem_univ _) h),
    sum_eq_single j (fun l _ hl => by rw [ite_eq_right (Ne.symm hl), mul_zero, mul_zero]) (fun h => absurd (mem_univ _) h), ite_eq_left rfl, ite_eq_left rfl, mul_one, mul_one]

theorem pick' (f : Fin 8 → Fin 8 → ℂ) (i j : Fin 8) : ∑ k, ∑ l, f k l * ((if i = l then 1 else 0) * (if j = k then 1 else 0)) = f j i := by
  rw [← pick f j i]; exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [mul_comm (if i = l then (1 : ℂ) else 0)]

/-- `Σ_ij ‖v_ij‖² = 56 c`. -/
theorem gram_trace {v : Fin 8 → Fin 8 → H} {c : ℂ} (h : ∀ i j k l, ⟪v i j, v k l⟫ = c * ((if i = k then 1 else 0) * (if j = l then 1 else 0) - (if i = l then 1 else 0) * (if j = k then 1 else 0))) :
    ∑ i, ∑ j, ⟪v i j, v i j⟫ = 56 * c := by
  have e : ∀ i j : Fin 8, ⟪v i j, v i j⟫ = c - if i = j then c else 0 := fun i j => by
    rw [h, ite_eq_left rfl, ite_eq_left rfl]
    by_cases k : i = j
    · subst k; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
    · rw [ite_eq_right k, ite_eq_right k]; ring
  simp only [e, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- **Contraction with arbitrary complex vectors.** -/
theorem contraction {v : Fin 8 → Fin 8 → H} {c : ℝ} (h : ∀ i j k l, ⟪v i j, v k l⟫ = (c : ℂ) * ((if i = k then 1 else 0) * (if j = l then 1 else 0) - (if i = l then 1 else 0) * (if j = k then 1 else 0))) (a b : Fin 8 → ℂ) :
    ‖∑ i, ∑ j, (a i * b j) • v i j‖ ^ 2 = c * ((∑ i, ‖a i‖ ^ 2) * (∑ i, ‖b i‖ ^ 2) - ‖∑ i, (starRingEnd ℂ) (a i) * b i‖ ^ 2) := by
  have n2 : ∀ x : ℂ, ((‖x‖ ^ 2 : ℝ) : ℂ) = (starRingEnd ℂ) x * x := fun x => by rw [← normSq_eq_norm_sq, normSq_eq_conj_mul_self]
  apply ofReal_injective
  rw [nsq]
  set u := ∑ i, ∑ j, (a i * b j) • v i j with hu
  have s2 : ∀ i j, ⟪v i j, u⟫ = c * (a i * b j - b i * a j) := fun i j => by
    have e : ⟪v i j, u⟫ = ∑ k, ∑ l, (c * (a k * b l)) * ((if i = k then 1 else 0) * (if j = l then 1 else 0)) - ∑ k, ∑ l, (c * (a k * b l)) * ((if i = l then 1 else 0) * (if j = k then 1 else 0)) := by
      rw [← sum_sub_distrib, hu, inner_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_sub_distrib, inner_sum]
      exact sum_congr rfl fun l _ => by rw [inner_smul_right, h]; ring
    rw [e, pick, pick']; ring
  have s1 : ⟪u, u⟫ = ∑ i, ∑ j, (starRingEnd ℂ) (a i) * (starRingEnd ℂ) (b j) * ⟪v i j, u⟫ := by
    nth_rewrite 1 [hu]
    simp only [sum_inner, inner_smul_left, map_mul]
  rw [s1]
  simp only [s2]
  rw [ofReal_mul, ofReal_sub, ofReal_mul, ofReal_sum, ofReal_sum, n2 (∑ i, _), mul_comm ((starRingEnd ℂ) (∑ i, _))]
  simp only [n2, map_sum, map_mul, conj_conj]
  rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun j _ => by ring

#print axioms vacuum
#print axioms vacuum_pair
#print axioms gram
#print axioms contraction
end
end FCP.GramHilbert
