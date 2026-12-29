import MixedAlgebra

/-! LOCAL CANDIDATE, not qualified. Quadratic expressions in anticommuting operators, in any complex algebra.

`quad c A = Σ A_st c_s c_t`, `quad2 c d A = Σ A_st c_s d_t`, `total θ A = Σ_a quad (θ · a) A`. For skew `A` the commutator with `total θ A` rotates every `θ · a` by `2A`.
`frame_sum` turns a completeness identity for a family of matrices into the value of the sum of the squares of their quadratic expressions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace FCP.GramAlgebra
noncomputable section
open Matrix Finset FCP.MixedAlgebra
variable {n κ E : Type*} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ] [Ring E] [Algebra ℂ E]

def quad2 (c d : n → E) (M : Matrix n n ℂ) : E := ∑ a, ∑ b, M a b • (c a * d b)
theorem quad_eq (c : n → E) (M : Matrix n n ℂ) : quad c M = quad2 c c M := rfl

theorem quad2_smul (c d : n → E) (r : ℂ) (M : Matrix n n ℂ) : quad2 c d (r • M) = r • quad2 c d M := by
  simp only [quad2, Matrix.smul_apply, smul_eq_mul, mul_smul, smul_sum]

/-- An operator that rotates both families by the skew matrix `σ` acts on the coefficient by a commutator. -/
theorem quad2_der {T : E} {c d : n → E} {σ : Matrix n n ℂ} (hc : ∀ b, T * c b = c b * T + ∑ a, σ a b • c a) (hd : ∀ b, T * d b = d b * T + ∑ a, σ a b • d a) (hσ : σᵀ = -σ) (M : Matrix n n ℂ) :
    T * quad2 c d M = quad2 c d M * T + quad2 c d (σ * M - M * σ) := by
  have s : ∀ x y, σ x y = -σ y x := fun x y => congrFun (congrFun hσ y) x
  have e : ∀ a b, T * (c a * d b) = c a * d b * T + (∑ k, σ k a • (c k * d b) + ∑ k, σ k b • (c a * d k)) := fun a b => by
    rw [← mul_assoc, hc, add_mul, mul_assoc, hd, mul_add, sum_mul, mul_sum]
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]; abel
  have key : ∑ a, ∑ b, M a b • (∑ k, σ k a • (c k * d b) + ∑ k, σ k b • (c a * d k)) = quad2 c d (σ * M - M * σ) := by
    have e1 : ∑ a, ∑ b, M a b • ∑ k, σ k a • (c k * d b) = ∑ k, ∑ b, (σ * M) k b • (c k * d b) := by
      simp only [smul_sum, smul_smul, Matrix.mul_apply, sum_smul]
      calc _ = ∑ a, ∑ k, ∑ b, (M a b * σ k a) • (c k * d b) := sum_congr rfl fun a _ => sum_comm
        _ = ∑ k, ∑ a, ∑ b, (M a b * σ k a) • (c k * d b) := sum_comm
        _ = _ := sum_congr rfl fun k _ => by rw [sum_comm]; exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by rw [mul_comm]
    have e2 : ∑ a, ∑ b, M a b • ∑ k, σ k b • (c a * d k) = -∑ a, ∑ k, (M * σ) a k • (c a * d k) := by
      simp only [smul_sum, smul_smul, Matrix.mul_apply, sum_smul, ← sum_neg_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun b _ => by rw [s k b, mul_neg, neg_smul]
    simp only [smul_add, sum_add_distrib]
    rw [e1, e2]
    simp only [quad2, Matrix.sub_apply, sub_smul, sum_sub_distrib]; abel
  rw [← key]
  simp only [quad2, mul_sum, mul_smul_comm, e, sum_mul, smul_mul_assoc, smul_add, sum_add_distrib]

/-- The relations of one family. -/
def Car1 (c : n → E) : Prop := ∀ s t, c s * c t + c t * c s = if s = t then 1 else 0

theorem quad_same {c : n → E} (hc : Car1 c) {A : Matrix n n ℂ} (hA : Aᵀ = -A) (t : n) : quad c A * c t = c t * quad c A + ∑ s, ((2 : ℂ) • A) s t • c s := by
  have a : ∀ x y, A x y = -A y x := fun x y => congrFun (congrFun hA y) x
  have e : ∀ x y, c x * c y * c t = c t * (c x * c y) + ((if y = t then c x else 0) - (if x = t then c y else 0)) := fun x y => by
    have h1 := hc y t
    have h2 := hc x t
    have h3 : c y * c t = (if y = t then 1 else 0) - c t * c y := eq_sub_of_add_eq h1
    have h4 : c x * c t = (if x = t then 1 else 0) - c t * c x := eq_sub_of_add_eq h2
    rw [mul_assoc, h3, mul_sub, ← mul_assoc, h4, sub_mul]
    split_ifs <;> noncomm_ring
  simp only [quad, sum_mul, smul_mul_assoc, e, smul_add, smul_sub, sum_add_distrib, sum_sub_distrib, mul_sum, mul_smul_comm, smul_ite, smul_zero, sum_ite_eq', mem_univ, ite_true]
  congr 1
  have k : ∑ x, ∑ y, (if x = t then A x y • c y else 0) = ∑ y, A t y • c y := by
    rw [sum_comm]; exact sum_congr rfl fun y _ => by simp only [sum_ite_eq', mem_univ, ite_true]
  rw [k, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by rw [a t x, Matrix.smul_apply, smul_eq_mul]; module

theorem quad_other {c : n → E} {d : E} (h : ∀ s, c s * d + d * c s = 0) (A : Matrix n n ℂ) : quad c A * d = d * quad c A := by
  have e : ∀ x y, c x * c y * d = d * (c x * c y) := fun x y => by
    have h1 : c y * d = -(d * c y) := eq_neg_of_add_eq_zero_left (h y)
    have h2 : c x * d = -(d * c x) := eq_neg_of_add_eq_zero_left (h x)
    rw [mul_assoc, h1, mul_neg, ← mul_assoc, h2]; noncomm_ring
  simp only [quad, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, e]

/-- The relations of several families. -/
def Car (θ : n → κ → E) : Prop := ∀ s t a b, θ s a * θ t b + θ t b * θ s a = if (s, a) = (t, b) then 1 else 0

theorem Car.one {θ : n → κ → E} (h : Car θ) (a : κ) : Car1 fun s => θ s a := fun s t => by
  refine (h s t a a).trans ?_
  by_cases e : s = t
  · rw [e, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right e, ite_eq_right fun k => e (congrArg Prod.fst k)]

theorem Car.cross {θ : n → κ → E} (h : Car θ) {a b : κ} (hab : a ≠ b) (s t : n) : θ s a * θ t b + θ t b * θ s a = 0 :=
  (h s t a b).trans (ite_eq_right fun k => hab (congrArg Prod.snd k))

/-- The spin generator of all families. -/
def total (θ : n → κ → E) (A : Matrix n n ℂ) : E := ∑ a, quad (fun s => θ s a) A

theorem total_spin {θ : n → κ → E} (h : Car θ) {A : Matrix n n ℂ} (hA : Aᵀ = -A) (b : κ) (t : n) : total θ A * θ t b = θ t b * total θ A + ∑ s, ((2 : ℂ) • A) s t • θ s b := by
  unfold total
  rw [sum_mul, mul_sum, ← add_sum_erase _ _ (mem_univ b), ← add_sum_erase _ (fun a => θ t b * quad (fun s => θ s a) A) (mem_univ b), quad_same (h.one b) hA,
    sum_congr rfl fun a ha => quad_other (fun s => h.cross (ne_of_mem_erase ha) s t) A]
  abel

theorem two_skew {A : Matrix n n ℂ} (hA : Aᵀ = -A) : ((2 : ℂ) • A)ᵀ = -((2 : ℂ) • A) := by rw [transpose_smul, hA, smul_neg]

theorem total_quad2 {θ : n → κ → E} (h : Car θ) {A : Matrix n n ℂ} (hA : Aᵀ = -A) (a b : κ) (B : Matrix n n ℂ) :
    total θ A * quad2 (fun s => θ s a) (fun s => θ s b) B = quad2 (fun s => θ s a) (fun s => θ s b) B * total θ A + (2 : ℂ) • quad2 (fun s => θ s a) (fun s => θ s b) (A * B - B * A) := by
  rw [quad2_der (total_spin h hA a) (total_spin h hA b) (two_skew hA), ← quad2_smul, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem total_total {θ : n → κ → E} (h : Car θ) {A : Matrix n n ℂ} (hA : Aᵀ = -A) (B : Matrix n n ℂ) : total θ A * total θ B = total θ B * total θ A + (2 : ℂ) • total θ (A * B - B * A) := by
  have e : ∀ a, total θ A * quad (fun s => θ s a) B = quad (fun s => θ s a) B * total θ A + (2 : ℂ) • quad (fun s => θ s a) (A * B - B * A) := fun a => total_quad2 h hA a a B
  conv_lhs => rw [show total θ B = ∑ a, quad (fun s => θ s a) B from rfl, mul_sum, sum_congr rfl fun a _ => e a, sum_add_distrib, ← sum_mul, ← smul_sum]
  rfl

/-- The same for one family. -/
theorem quad_quad {c : n → E} (hc : Car1 c) {A : Matrix n n ℂ} (hA : Aᵀ = -A) (B : Matrix n n ℂ) : quad c A * quad c B = quad c B * quad c A + (2 : ℂ) • quad c (A * B - B * A) := by
  rw [quad_eq c B, quad2_der (quad_same hc hA) (quad_same hc hA) (two_skew hA), quad_eq c (A * B - B * A), ← quad2_smul, smul_mul_assoc, mul_smul_comm, smul_sub]

/-! ### The sum of squares of a complete family. -/

/-- `Σ_p B(p)_ab B(p)_cd = k (δ_ac δ_bd − δ_ad δ_bc)` on the index set `S`, and zero outside. Then `Σ_p (quad c B(p))² = −k/2 · |S|(|S|−1)`. -/
theorem frame_sum {ι : Type*} [Fintype ι] {c : n → E} (hc : Car1 c) {B : ι → Matrix n n ℂ} {S : Finset n} {k : ℂ}
    (hB : ∀ a b e f, ∑ p, B p a b * B p e f = if a ∈ S ∧ b ∈ S then k * ((if e = a then 1 else 0) * (if f = b then 1 else 0) - (if f = a then 1 else 0) * (if e = b then 1 else 0)) else 0) :
    ∑ p, quad c (B p) * quad c (B p) = (-(k / 2) * ((S.card : ℂ) * ((S.card : ℂ) - 1))) • (1 : E) := by
  have h2 : ∀ a, c a * c a = (1 / 2 : ℂ) • (1 : E) := fun a => by
    have := hc a a
    rw [ite_eq_left rfl, ← two_smul ℂ] at this
    rw [← this, smul_smul]; norm_num
  have t : ∀ a b, c a * c b * (c a * c b) - c a * c b * (c b * c a) = (if a = b then 0 else -(1 / 2 : ℂ)) • (1 : E) := fun a b => by
    have r1 : c a * c b * (c b * c a) = (1 / 4 : ℂ) • (1 : E) := by
      calc _ = c a * (c b * c b) * c a := by noncomm_ring
        _ = _ := by rw [h2, mul_smul_comm, mul_one, smul_mul_assoc, h2, smul_smul]; norm_num
    by_cases h : a = b
    · subst h; rw [ite_eq_left rfl, sub_self, zero_smul]
    · have h3 : c b * c a = -(c a * c b) := eq_neg_of_add_eq_zero_left ((hc b a).trans (ite_eq_right (Ne.symm h)))
      have r2 : c a * c b * (c a * c b) = -((1 / 4 : ℂ) • (1 : E)) := by
        rw [← r1, h3]; noncomm_ring
      rw [r1, r2, ite_eq_right h]; module
  calc ∑ p, quad c (B p) * quad c (B p) = ∑ p, ∑ a, ∑ b, ∑ e, ∑ f, (B p a b * B p e f) • (c a * c b * (c e * c f)) := by
        refine sum_congr rfl fun p _ => ?_
        simp only [quad]
        rw [sum_mul]; refine sum_congr rfl fun a _ => ?_
        rw [sum_mul]; refine sum_congr rfl fun b _ => ?_
        rw [mul_sum]; refine sum_congr rfl fun e _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun f _ => smul_mul_smul_comm ..
    _ = ∑ a, ∑ b, ∑ e, ∑ f, (∑ p, B p a b * B p e f) • (c a * c b * (c e * c f)) := by
        simp only [sum_smul]
        rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun e _ => ?_
        rw [sum_comm]
    _ = ∑ a, ∑ b, if a ∈ S ∧ b ∈ S then k • (c a * c b * (c a * c b) - c a * c b * (c b * c a)) else 0 := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        simp only [hB]
        split_ifs
        · simp only [mul_sub, sub_smul, sum_sub_distrib, mul_smul, smul_sub]
          simp only [ite_smul, one_smul, zero_smul, smul_ite, smul_zero, sum_ite_eq', mem_univ, ite_true]
          congr 1
          rw [sum_comm]
          simp only [sum_ite_eq', mem_univ, ite_true]
        · simp only [zero_smul, sum_const_zero]
    _ = ∑ a ∈ S, ∑ b ∈ S, (if a = b then 0 else -(k / 2)) • (1 : E) := by
        have u : ∀ (F : n → n → E), ∑ a, ∑ b, (if a ∈ S ∧ b ∈ S then F a b else 0) = ∑ a ∈ S, ∑ b ∈ S, F a b := fun F => by
          simp only [ite_and]
          rw [← sum_filter_add_sum_filter_not univ (· ∈ S)]
          rw [sum_congr rfl fun a ha => sum_congr rfl fun b _ => ite_eq_left (mem_filter.mp ha).2, sum_eq_zero (s := univ.filter fun a => a ∉ S) fun a ha => sum_eq_zero fun b _ => ite_eq_right (mem_filter.mp ha).2, add_zero, filter_mem_eq_inter, univ_inter]
          exact sum_congr rfl fun a _ => by rw [← sum_filter, filter_mem_eq_inter, univ_inter]
        rw [u]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        rw [t, smul_smul]; congr 1
        split_ifs <;> ring
    _ = _ := by
        simp only [← sum_smul]
        congr 1
        have : ∀ a ∈ S, ∑ b ∈ S, (if a = b then 0 else -(k / 2)) = -(k / 2) * ((S.card : ℂ) - 1) := fun a ha => by
          rw [← add_sum_erase _ _ ha, ite_eq_left rfl, zero_add, sum_congr rfl fun b hb => ite_eq_right (ne_of_mem_erase hb).symm, sum_const, card_erase_of_mem ha, nsmul_eq_mul, Nat.cast_sub (card_pos.mpr ⟨a, ha⟩)]
          push_cast; ring
        rw [sum_congr rfl this, sum_const, nsmul_eq_mul]; ring

#print axioms total_total
#print axioms total_quad2
#print axioms frame_sum
end
end FCP.GramAlgebra
