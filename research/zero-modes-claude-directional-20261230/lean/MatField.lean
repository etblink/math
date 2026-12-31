import CoreShape

/-! LOCAL CANDIDATE, not qualified. Symmetric matrix fields on the space of nine rows and three columns that turn with the columns.

`MF M`: `M` is continuous and symmetric, invariant under row rotations, and `M(x H) = H M(x) H` for every half turn `H` of the columns.
**`MF.zero`**: such a field vanishes everywhere if its entry `(0,0)` vanishes at all points `lit σ` with entries `σ` at `(8,0), (7,1), (0,2)`.
The other entries follow from half turns: off the diagonal the matrix vanishes, and the diagonal entries are values of the first one. -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace FCP.MatField
noncomputable section
open Finset FCP.DiagonalForm FCP.QuarticForm FCP.InvariantPowers FCP.SeedMoments FCP.SectionParity FCP.CoreShape
open FCP.TriangleGauge (sp)

abbrev M3 := Fin 3 → Fin 3 → ℝ
/-- The half turn about `m`. -/
def hm (m : Fin 3 → ℝ) (j k : Fin 3) : ℝ := 2 * m j * m k - if j = k then 1 else 0

structure MF (M : Pt → M3) : Prop where
  cont : ∀ j k, Continuous fun x => M x j k
  symm : ∀ x j k, M x j k = M x k j
  row : ∀ j k, RowInv fun x => M x j k
  col : ∀ m : Fin 3 → ℝ, ∑ b, m b ^ 2 = 1 → ∀ x j k, M (ht m x) j k = ∑ a, ∑ b, hm m j a * hm m k b * M x a b

theorem MF.sub {M N : Pt → M3} (h : MF M) (h' : MF N) : MF fun x j k => M x j k - N x j k where
  cont j k := (h.cont j k).sub (h'.cont j k)
  symm x j k := by rw [h.symm, h'.symm]
  row j k i i' hi t x := by have a := h.row j k i i' hi t x; have b := h'.row j k i i' hi t x; dsimp only at a b ⊢; rw [a, b]
  col m hm x j k := by rw [h.col m hm, h'.col m hm]; simp only [mul_sub, sum_sub_distrib]

theorem hm_orth {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1) (a a' : Fin 3) : ∑ j, hm m j a * hm m j a' = if a = a' then 1 else 0 := by
  rw [Fin.sum_univ_three] at h ⊢
  unfold hm
  fin_cases a <;> fin_cases a' <;> simp <;> first
    | linear_combination (4 * m 0 ^ 2) * h
    | linear_combination (4 * m 1 ^ 2) * h
    | linear_combination (4 * m 2 ^ 2) * h
    | linear_combination (4 * m 0 * m 1) * h
    | linear_combination (4 * m 0 * m 2) * h
    | linear_combination (4 * m 1 * m 2) * h

/-- Squared length. -/
def nm (A : M3) : ℝ := ∑ j, ∑ k, A j k ^ 2
theorem nm_turn {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1) (A : M3) : nm (fun j k => ∑ a, ∑ b, hm m j a * hm m k b * A a b) = nm A := by
  have o := hm_orth h
  have e (j k) : (∑ a, ∑ b, hm m j a * hm m k b * A a b) ^ 2 = ∑ a, ∑ b, ∑ a', ∑ b', (hm m j a * hm m j a') * (hm m k b * hm m k b') * (A a b * A a' b') := by
    rw [sq, sum_mul]; refine sum_congr rfl fun a _ => ?_
    rw [sum_mul]; refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun a' _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun b' _ => by ring
  unfold nm
  calc ∑ j, ∑ k, (∑ a, ∑ b, hm m j a * hm m k b * A a b) ^ 2
      = ∑ a, ∑ b, ∑ a', ∑ b', (∑ j, hm m j a * hm m j a') * (∑ k, hm m k b * hm m k b') * (A a b * A a' b') := by
        simp only [e, sum_mul_sum, sum_mul]
        rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
        simp only [Fin.sum_univ_three]; ring
    _ = ∑ j, ∑ k, A j k ^ 2 := by
        simp only [o, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        simp [sq]

theorem MF.inv {M : Pt → M3} (h : MF M) : Inv fun x => nm (M x) where
  row i j hi t x := by
    have : M (rowRot i j t x) = M x := by funext a b; exact h.row a b i j hi t x
    rw [this]
  col b c hb t x := by
    have s (φ : ℝ) (y : Pt) : nm (M (ht (tv b c φ) y)) = nm (M y) := by
      have : M (ht (tv b c φ) y) = fun j k => ∑ a, ∑ b', hm (tv b c φ) j a * hm (tv b c φ) k b' * M y a b' := by funext j k; exact h.col _ (tv_unit hb φ) y j k
      rw [this, nm_turn (tv_unit hb φ)]
    rw [col_turn hb, s, s]
theorem MF.ncont {M : Pt → M3} (h : MF M) : Continuous fun x => nm (M x) :=
  continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => (h.cont j k).pow 2

/-! ### Rows of a diagonal point -/
/-- A quarter turn exchanges two rows, one of them zero. -/
theorem move {f : Pt → ℝ} (hf : RowInv f) {i j : Fin 9} (h : i ≠ j) (x : Pt) (z : ∀ a, x (i, a) = 0) :
    f (fun p => if p.1 = i then x (j, p.2) else if p.1 = j then 0 else x p) = f x := by
  rw [← hf i j h (Real.pi / 2) x]
  congr 1; funext ⟨k, a⟩
  by_cases hk : k = i
  · subst hk; rw [rot_i, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  · by_cases hk' : k = j
    · subst hk'; rw [rot_j h, Real.cos_pi_div_two, Real.sin_pi_div_two, z]; simp [hk]
    · rw [rot_k hk hk']; simp [hk, hk']
/-- A half turn changes the sign of a row, with a spare zero row. -/
theorem sign {f : Pt → ℝ} (hf : RowInv f) {i j : Fin 9} (h : i ≠ j) (x : Pt) (z : ∀ a, x (j, a) = 0) : f (fun p => if p.1 = i then -x p else x p) = f x := by
  rw [← hf i j h Real.pi x]
  congr 1; funext ⟨k, a⟩
  by_cases hk : k = i
  · subst hk; rw [rot_i, Real.cos_pi, Real.sin_pi]; simp
  · by_cases hk' : k = j
    · subst hk'; rw [rot_j h, Real.cos_pi, Real.sin_pi]; simp [hk, z]
    · rw [rot_k hk hk']; simp [hk]

theorem dg_lit {f : Pt → ℝ} (hf : RowInv f) (σ : Fin 3 → ℝ) : f (dg σ) = f (lit σ) := by
  have a := move hf (i := 8) (j := 0) (by decide) (dg σ) (by intro a; fin_cases a <;> simp [dg])
  have b := move hf (i := 7) (j := 1) (by decide) (fun p => if p.1 = 8 then dg σ (0, p.2) else if p.1 = 0 then 0 else dg σ p) (by intro a; fin_cases a <;> simp [dg])
  have c := move hf (i := 0) (j := 2) (by decide)
    (fun p => if p.1 = 7 then (fun p : Fin 9 × Fin 3 => if p.1 = 8 then dg σ (0, p.2) else if p.1 = 0 then 0 else dg σ p) (1, p.2) else if p.1 = 1 then 0 else
      (fun p : Fin 9 × Fin 3 => if p.1 = 8 then dg σ (0, p.2) else if p.1 = 0 then 0 else dg σ p) p) (by intro a; fin_cases a <;> simp [dg])
  rw [← a, ← b, ← c]
  congr 1; funext ⟨k, a⟩
  fin_cases k <;> fin_cases a <;> simp [dg, lit, sp]

/-- Signs of the entries do not matter for row invariant functions. -/
theorem lit_neg {f : Pt → ℝ} (hf : RowInv f) (σ : Fin 3 → ℝ) (b : Fin 3) : f (lit (Function.update σ b (-σ b))) = f (lit σ) := by
  have hs : sp b ≠ 1 := by revert b; decide
  have inj : ∀ a b : Fin 3, sp a = sp b → a = b := by decide
  rw [← sign hf hs (lit σ) (by intro a; fin_cases a <;> simp [lit, sp])]
  congr 1; funext ⟨k, a⟩
  unfold lit; dsimp only
  by_cases hk : k = sp b
  · by_cases ha : k = sp a
    · have : a = b := inj a b (ha ▸ hk); subst this; simp [hk]
    · simp only [hk, ite_true]; rw [ite_eq_right (hk ▸ ha), ite_eq_right (hk ▸ ha), neg_zero]
  · rw [ite_eq_right hk]
    by_cases ha : k = sp a
    · have : a ≠ b := fun e => hk (e ▸ ha)
      rw [ite_eq_left ha, ite_eq_left ha, Function.update_of_ne this]
    · rw [ite_eq_right ha, ite_eq_right ha]
theorem lit_signs {f : Pt → ℝ} (hf : RowInv f) {σ τ : Fin 3 → ℝ} (h : ∀ b, τ b = σ b ∨ τ b = -σ b) : f (lit τ) = f (lit σ) := by
  have s (σ : Fin 3 → ℝ) (b : Fin 3) (r : ℝ) (hr : r = σ b ∨ r = -σ b) : f (lit (Function.update σ b r)) = f (lit σ) := by
    rcases hr with rfl | rfl
    · rw [Function.update_eq_self]
    · exact lit_neg hf σ b
  have e : τ = Function.update (Function.update (Function.update σ 0 (τ 0)) 1 (τ 1)) 2 (τ 2) := by funext b; fin_cases b <;> simp [Function.update]
  rw [e, s _ 2 _ (by simpa [Function.update] using h 2), s _ 1 _ (by simpa [Function.update] using h 1), s _ 0 _ (h 0)]

/-! ### The matrix at a diagonal point -/
variable {M : Pt → M3} (h : MF M)
include h

theorem unit_e (c : Fin 3) : ∑ b : Fin 3, (if b = c then (1 : ℝ) else 0) ^ 2 = 1 := by fin_cases c <;> simp [Fin.sum_univ_three]
theorem MF.off (σ : Fin 3 → ℝ) {j k : Fin 3} (hjk : j ≠ k) : M (lit σ) j k = 0 := by
  have c := h.col (fun b => if b = j then 1 else 0) (unit_e h j) (lit σ) j k
  have e : CoreShape.ht (fun b => if b = j then 1 else 0) (lit σ) = lit fun b => if b = j then σ b else -σ b := by
    funext ⟨i, a⟩
    unfold CoreShape.ht lit; dsimp only
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    by_cases ha : a = j
    · subst ha; simp; split_ifs <;> ring
    · simp [ha]; split_ifs <;> simp
  rw [e, lit_signs (h.row j k) (σ := σ) (fun b => by split_ifs; exacts [Or.inl rfl, Or.inr rfl])] at c
  unfold hm at c
  simp only [Fin.sum_univ_three] at c
  fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | (simp at c ⊢; linarith)

/-- Exchange of two entries. -/
def ex (b c : Fin 3) (σ : Fin 3 → ℝ) : Fin 3 → ℝ := fun a => σ (Equiv.swap b c a)
theorem half_sq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
theorem MF.swap (σ : Fin 3 → ℝ) {b c : Fin 3} (hbc : b ≠ c) (j : Fin 3) : M (lit (ex b c σ)) j j = M (lit σ) (Equiv.swap b c j) (Equiv.swap b c j) := by
  have hs := half_sq h
  have hu : ∑ a : Fin 3, (if a = b ∨ a = c then 1 / Real.sqrt 2 else 0) ^ 2 = 1 := by
    rw [Fin.sum_univ_three]; fin_cases b <;> fin_cases c <;> first | exact absurd rfl hbc | (simp [sq] at hs ⊢; linarith)
  have t := h.col (fun a => if a = b ∨ a = c then 1 / Real.sqrt 2 else 0) hu (lit σ) j j
  have hsp : sp b ≠ sp c := fun e => hbc ((by decide : ∀ a b : Fin 3, sp a = sp b → a = b) b c e)
  -- the rows `sp b`, `sp c` are exchanged by a quarter turn
  have r := h.row j j (sp b) (sp c) hsp (Real.pi / 2) (CoreShape.ht (fun a => if a = b ∨ a = c then 1 / Real.sqrt 2 else 0) (lit σ))
  dsimp only at r
  have e : rowRot (sp b) (sp c) (Real.pi / 2) (CoreShape.ht (fun a => if a = b ∨ a = c then 1 / Real.sqrt 2 else 0) (lit σ)) = lit fun a => if a = b then ex b c σ a else -ex b c σ a := by
    funext ⟨i, a⟩
    have q (i : Fin 9) (a : Fin 3) : CoreShape.ht (fun a => if a = b ∨ a = c then 1 / Real.sqrt 2 else 0) (lit σ) (i, a) = if a = b then lit σ (i, c) else if a = c then lit σ (i, b) else -lit σ (i, a) := by
      unfold CoreShape.ht; dsimp only; rw [Fin.sum_univ_three]
      generalize 1 / Real.sqrt 2 = z at hs
      fin_cases b <;> fin_cases c <;> first
        | exact absurd rfl hbc
        | (fin_cases a <;> simp <;> first
            | linear_combination (2 * lit σ (i, 0) + 2 * lit σ (i, 1)) * hs
            | linear_combination (2 * lit σ (i, 0) + 2 * lit σ (i, 2)) * hs
            | linear_combination (2 * lit σ (i, 1) + 2 * lit σ (i, 2)) * hs)
    have cs : i = sp b ∨ i = sp c ∨ (i ≠ sp b ∧ i ≠ sp c) := by tauto
    rcases cs with rfl | rfl | ⟨hb, hc⟩
    · rw [rot_i, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, zero_add, one_mul, q]
      fin_cases b <;> fin_cases c <;> first | exact absurd rfl hbc | (fin_cases a <;> simp [lit, sp, ex, Equiv.swap_apply_def])
    · rw [rot_j hsp, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, add_zero, q]
      fin_cases b <;> fin_cases c <;> first | exact absurd rfl hbc | (fin_cases a <;> simp [lit, sp, ex, Equiv.swap_apply_def])
    · rw [rot_k hb hc, q]
      fin_cases b <;> fin_cases c <;> first
        | exact absurd rfl hbc
        | (fin_cases a <;> simp [lit, sp, ex, Equiv.swap_apply_def] at hb hc ⊢ <;> (try simp [hb, hc]) <;> (try (clear q hsp hu t r)) <;> (try split_ifs) <;> (try simp_all))
  rw [e, lit_signs (h.row j j) (σ := ex b c σ) (fun a => by split_ifs; exacts [Or.inl rfl, Or.inr rfl])] at r
  rw [r, t]
  have o (a a' : Fin 3) (n : a ≠ a') : M (lit σ) a a' = 0 := h.off σ n
  have o01 := o 0 1 (by decide); have o02 := o 0 2 (by decide); have o12 := o 1 2 (by decide)
  have o10 := o 1 0 (by decide); have o20 := o 2 0 (by decide); have o21 := o 2 1 (by decide)
  unfold hm
  simp only [Fin.sum_univ_three, o01, o02, o12, o10, o20, o21, mul_zero, add_zero, zero_add]
  generalize 1 / Real.sqrt 2 = z at hs
  have hs' : 2 * z * z = 1 := by linarith
  fin_cases b <;> fin_cases c <;> first
    | exact absurd rfl hbc
    | (fin_cases j <;> simp [Equiv.swap_apply_def, hs'])

/-- **A field that vanishes in one entry on the diagonal points vanishes.** -/
theorem MF.zero (h0 : ∀ σ, M (lit σ) 0 0 = 0) (x : Pt) (j k : Fin 3) : M x j k = 0 := by
  have d (σ : Fin 3 → ℝ) (j k : Fin 3) : M (lit σ) j k = 0 := by
    by_cases hjk : j = k
    · subst hjk
      by_cases hj : j = 0
      · subst hj; exact h0 σ
      · have s2 := h.swap σ (Ne.symm hj) 0
        rw [h0, Equiv.swap_apply_left] at s2; exact s2.symm
    · exact h.off σ hjk
  obtain ⟨σ, hσ, -⟩ := diagonal₃ h.ncont h.inv x
  have n : nm (M x) = 0 := by
    rw [← hσ]; unfold nm
    exact sum_eq_zero fun j _ => sum_eq_zero fun k _ => by rw [dg_lit (h.row j k), d σ j k]; norm_num
  unfold nm at n
  have := (sum_eq_zero_iff_of_nonneg fun j _ => sum_nonneg fun k _ => sq_nonneg _).mp n j (mem_univ _)
  exact pow_eq_zero_iff (two_ne_zero) |>.mp ((sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp this k (mem_univ _))

#print axioms MF.zero
end
end FCP.MatField
