import Mathlib

/-! LOCAL CANDIDATE, not qualified. Mathlib only. Tools for obligation D2 of `PROOF_OBLIGATION_ODD`.

* `four`: four commuting operators with square `-1` whose sum kills `y` have product `1` on `y`.
* `nf`: the sign from sorting a word in anticommuting generators.
* `joint`: a statement about vectors with a property that is stable under commuting operators `K u`, `K u ^ 2 = -1`, needs a proof only for joint eigenvectors. -/
set_option autoImplicit false

namespace FCP.CliffordWords
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Four commuting operators with square `-1`.** No spectral argument. -/
theorem four {a b c d : Module.End ℂ V} (ab : a * b = b * a) (ac : a * c = c * a) (ad : a * d = d * a) (bc : b * c = c * b) (bd : b * d = d * b) (cd : c * d = d * c)
    (ha : a * a = -1) (hb : b * b = -1) (hc : c * c = -1) (hd : d * d = -1) {y : V} (h : (a + b + c + d) y = 0) : (a * b * (c * d)) y = y := by
  have h1 : (a + b) y = -((c + d) y) := by
    rw [add_assoc (a + b), LinearMap.add_apply] at h; exact eq_neg_of_add_eq_zero_left h
  have h2 : ((a + b) * (a + b)) y = ((c + d) * (c + d)) y := by
    have hcomm : (a + b) * (c + d) = (c + d) * (a + b) := by
      simp only [mul_add, add_mul, ac, ad, bc, bd]; abel
    rw [Module.End.mul_apply, h1, map_neg, ← Module.End.mul_apply, hcomm, Module.End.mul_apply, h1, map_neg, neg_neg, Module.End.mul_apply]
  have e1 : (a + b) * (a + b) = -2 + 2 * (a * b) := by
    rw [mul_add, add_mul, add_mul, ha, hb, ← ab, two_mul, show (-2 : Module.End ℂ V) = -1 + -1 by norm_num]; abel
  have e2 : (c + d) * (c + d) = -2 + 2 * (c * d) := by
    rw [mul_add, add_mul, add_mul, hc, hd, ← cd, two_mul, show (-2 : Module.End ℂ V) = -1 + -1 by norm_num]; abel
  rw [e1, e2, LinearMap.add_apply, LinearMap.add_apply, add_right_inj, two_mul, two_mul, LinearMap.add_apply, LinearMap.add_apply, ← two_smul ℂ, ← two_smul ℂ] at h2
  have h3 : (a * b) y = (c * d) y := smul_right_injective V (two_ne_zero (α := ℂ)) h2
  rw [Module.End.mul_apply (a * b), ← h3, ← Module.End.mul_apply]
  have h4 : a * b * (a * b) = 1 := by
    calc a * b * (a * b) = a * (b * a) * b := by noncomm_ring
      _ = (a * a) * (b * b) := by rw [← ab]; noncomm_ring
      _ = 1 := by rw [ha, hb]; norm_num
  rw [h4, Module.End.one_apply]

/-! ### Words. -/
section Words
variable {n : ℕ}

/-- Insert a generator into a sorted word; the integer is the sign. -/
def ins (a : Fin n) : List (Fin n) → ℤ × List (Fin n)
  | [] => (1, [a])
  | b :: l => if a < b then (1, a :: b :: l) else if a = b then (1, l) else (-(ins a l).1, b :: (ins a l).2)

/-- Sorted form of a word, with its sign. -/
def nf : List (Fin n) → ℤ × List (Fin n)
  | [] => (1, [])
  | a :: l => ((nf l).1 * (ins a (nf l).2).1, (ins a (nf l).2).2)

/-- The product of the generators. -/
def word (m : Fin n → Module.End ℂ V) (l : List (Fin n)) : Module.End ℂ V := (l.map m).prod

theorem word_append (m : Fin n → Module.End ℂ V) (l l' : List (Fin n)) : word m (l ++ l') = word m l * word m l' := by
  unfold word; rw [List.map_append, List.prod_append]

variable {m : Fin n → Module.End ℂ V}

theorem ins_word (hs : ∀ a, m a * m a = 1) (hc : ∀ a b, a ≠ b → m a * m b = -(m b * m a)) (a : Fin n) (l : List (Fin n)) : m a * word m l = (ins a l).1 • word m (ins a l).2 := by
  induction l with
  | nil => simp [ins, word]
  | cons b l ih =>
    have e : word m (b :: l) = m b * word m l := by simp [word]
    unfold ins
    split_ifs with h1 h2
    · simp [word]
    · subst h2; rw [e, ← mul_assoc, hs, one_mul, one_smul]
    · have e' : word m (b :: (ins a l).2) = m b * word m (ins a l).2 := by simp [word]
      rw [e, e', ← mul_assoc, hc a b h2, neg_mul, mul_assoc, ih, mul_smul_comm, neg_smul]

theorem nf_word (hs : ∀ a, m a * m a = 1) (hc : ∀ a b, a ≠ b → m a * m b = -(m b * m a)) (l : List (Fin n)) : word m l = (nf l).1 • word m (nf l).2 := by
  induction l with
  | nil => simp [nf, word]
  | cons a l ih =>
    have e : word m (a :: l) = m a * word m l := by simp [word]
    rw [e, ih, mul_smul_comm, ins_word hs hc, smul_smul]; rfl

/-- Words with the same sorted form are equal. -/
theorem word_eq (hs : ∀ a, m a * m a = 1) (hc : ∀ a b, a ≠ b → m a * m b = -(m b * m a)) {l l' : List (Fin n)} (h : nf l = nf l') : word m l = word m l' := by
  rw [nf_word hs hc l, nf_word hs hc l', h]

theorem word_neg_one (hs : ∀ a, m a * m a = 1) (hc : ∀ a b, a ≠ b → m a * m b = -(m b * m a)) {l : List (Fin n)} (h : nf l = (-1, [])) : word m l = -1 := by
  rw [nf_word hs hc l, h]; simp [word]
end Words

/-! ### Joint eigenvectors. -/

/-- `± i`. -/
noncomputable def ev (b : Bool) : ℂ := if b then Complex.I else -Complex.I

theorem joint {k : ℕ} (K : Fin k → Module.End ℂ V) (hK : ∀ u, K u * K u = -1) (hcomm : ∀ u v, K u * K v = K v * K u) (H C : Submodule ℂ V) (hH : ∀ u, ∀ y ∈ H, K u y ∈ H)
    (h : ∀ ε : Fin k → Bool, ∀ y ∈ H, (∀ u, K u y = ev (ε u) • y) → y ∈ C) : H ≤ C := by
  have key : ∀ s : Finset (Fin k), ∀ y ∈ H, (∀ u ∉ s, ∃ b, K u y = ev b • y) → y ∈ C := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro y hy h1
      choose ε hε using fun u => h1 u (Finset.notMem_empty u)
      exact h ε y hy hε
    | insert u s hu ih =>
      intro y hy h1
      have hKK : K u (K u y) = -y := by rw [← Module.End.mul_apply, hK]; simp
      have part : ∀ b, y + (-ev b) • K u y ∈ C := fun b => by
        refine ih _ (H.add_mem hy (H.smul_mem _ (hH u y hy))) fun v hv => ?_
        by_cases hvu : v = u
        · subst hvu
          refine ⟨b, ?_⟩
          have hb : ev b * ev b = -1 := by cases b <;> simp [ev]
          rw [map_add, map_smul, hKK, smul_add, smul_smul, mul_neg, hb, neg_neg, one_smul, smul_neg, neg_smul, neg_neg, add_comm]
        · obtain ⟨b', hb'⟩ := h1 v (by rw [Finset.mem_insert, not_or]; exact ⟨hvu, hv⟩)
          refine ⟨b', ?_⟩
          rw [map_add, map_smul, ← Module.End.mul_apply, hcomm v u, Module.End.mul_apply, hb', map_smul, smul_add, smul_comm]
      have hsum : y = (2⁻¹ : ℂ) • ((y + (-ev true) • K u y) + (y + (-ev false) • K u y)) := by
        have : (y + (-ev true) • K u y) + (y + (-ev false) • K u y) = (2 : ℂ) • y := by
          simp only [ev, ite_true, Bool.false_eq_true, ite_false, neg_neg, neg_smul, two_smul]; abel
        rw [this, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      rw [hsum]
      exact C.smul_mem _ (C.add_mem (part true) (part false))
  exact fun y hy => key Finset.univ y hy fun u hu => absurd (Finset.mem_univ u) hu

#print axioms four
#print axioms word_eq
#print axioms word_neg_one
#print axioms joint
end FCP.CliffordWords
