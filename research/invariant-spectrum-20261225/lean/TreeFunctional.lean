import SeedSum
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52YukawaAnchor

/-! LOCAL CANDIDATE, not qualified. The sum of `SeedSum` as a linear functional on the fermion space, and its behaviour under the pairs `θ_{s,1} θ_{s,2}`.

`L 8 ∅` sums the coordinates with one particle of colour 1 or 2 in each pair of modes and no particle of colour 0, with the phases of `tree`.
`pair_even`, `pair_odd`: it is a left eigenfunctional of each pair, with eigenvalue `- phase j`. -/
set_option autoImplicit false

namespace FCP.TreeFunctional
noncomputable section
open Finset FCP.BFSSMSYCoefficientCarrier FCP.BFSSMSYNormalizedToggle FCP.BFSSMSYPackedMask FCP.SeedSum

/-- The mode of colour 1 in pair `j`. -/
def b₁ (j : Fin 8) : Fin 24 := ⟨3 * j.val + 1, by omega⟩
/-- The mode of colour 2 in pair `j`. -/
def b₂ (j : Fin 8) : Fin 24 := ⟨3 * j.val + 2, by omega⟩

def phase (j : Fin 8) : ℂ := if 4 ≤ j.val then Complex.I else -Complex.I

/-- The functional. -/
def L : (k : ℕ) → k ≤ 8 → Finset (Fin 24) → (Finset (Fin 24) → ℂ) →ₗ[ℂ] ℂ
  | 0, _, A => LinearMap.proj A
  | j + 1, h, A => L j (by omega) (insert (b₁ ⟨j, h⟩) A) + phase ⟨j, h⟩ • L j (by omega) (insert (b₂ ⟨j, h⟩) A)

theorem L_succ (j : ℕ) (h : j + 1 ≤ 8) (A : Finset (Fin 24)) (c : Finset (Fin 24) → ℂ) : L (j + 1) h A c = L j (by omega) (insert (b₁ ⟨j, h⟩) A) c + phase ⟨j, h⟩ * L j (by omega) (insert (b₂ ⟨j, h⟩) A) c := rfl

/-- `T` turns the choice in pair `j`. -/
def Turns (j : Fin 8) (T : (Finset (Fin 24) → ℂ) → (Finset (Fin 24) → ℂ)) : Prop :=
  ∀ c A, b₁ j ∉ A → b₂ j ∉ A → T c (insert (b₁ j) A) = c (insert (b₂ j) A) ∧ T c (insert (b₂ j) A) = -c (insert (b₁ j) A)

theorem ne_of_pair {i j : Fin 8} (h : i ≠ j) : b₁ i ≠ b₁ j ∧ b₁ i ≠ b₂ j ∧ b₂ i ≠ b₁ j ∧ b₂ i ≠ b₂ j := by
  have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> · have := congrArg Fin.val e; simp only [b₁, b₂] at this; omega

theorem below {j : Fin 8} {T} (hT : Turns j T) (c : Finset (Fin 24) → ℂ) (k : ℕ) (hk : k ≤ j.val) : ∀ A, b₁ j ∉ A → b₂ j ∉ A →
    L k (hk.trans j.isLt.le) (insert (b₁ j) A) (T c) = L k (hk.trans j.isLt.le) (insert (b₂ j) A) c ∧ L k (hk.trans j.isLt.le) (insert (b₂ j) A) (T c) = -L k (hk.trans j.isLt.le) (insert (b₁ j) A) c := by
  induction k with
  | zero => exact fun A h1 h2 => hT c A h1 h2
  | succ k ih =>
    intro A h1 h2
    have hn : (⟨k, by omega⟩ : Fin 8) ≠ j := fun e => by have := congrArg Fin.val e; simp at this; omega
    obtain ⟨e1, e2, e3, e4⟩ := ne_of_pair hn
    obtain ⟨p1, p2⟩ := ih (by omega) (insert (b₁ ⟨k, by omega⟩) A) (by simp [Ne.symm e1, h1]) (by simp [Ne.symm e2, h2])
    obtain ⟨q1, q2⟩ := ih (by omega) (insert (b₂ ⟨k, by omega⟩) A) (by simp [Ne.symm e3, h1]) (by simp [Ne.symm e4, h2])
    rw [L_succ, L_succ, L_succ, L_succ, insert_comm _ (b₁ j), insert_comm _ (b₁ j), insert_comm _ (b₂ j), insert_comm _ (b₂ j), p1, p2, q1, q2]
    exact ⟨rfl, by ring⟩

theorem phase_sq (j : Fin 8) : phase j * phase j = -1 := by
  unfold phase; split_ifs <;> simp

/-- **Left eigenfunctional.** -/
theorem turned {j : Fin 8} {T} (hT : Turns j T) (c : Finset (Fin 24) → ℂ) (k : ℕ) (hj : j.val < k) (hk : k ≤ 8) : ∀ A, b₁ j ∉ A → b₂ j ∉ A → L k hk A (T c) = -phase j * L k hk A c := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro A h1 h2
    rw [L_succ, L_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · have hn : (⟨k, hk⟩ : Fin 8) ≠ j := fun e => by have := congrArg Fin.val e; simp at this; omega
      obtain ⟨e1, e2, e3, e4⟩ := ne_of_pair hn
      rw [ih h (by omega) (insert (b₁ ⟨k, hk⟩) A) (by simp [Ne.symm e1, h1]) (by simp [Ne.symm e2, h2]), ih h (by omega) (insert (b₂ ⟨k, hk⟩) A) (by simp [Ne.symm e3, h1]) (by simp [Ne.symm e4, h2])]
      ring
    · obtain rfl : j = ⟨k, hk⟩ := Fin.ext h
      obtain ⟨p1, p2⟩ := below hT c k le_rfl A h1 h2
      rw [p1, p2]
      linear_combination (L k (by omega) (insert (b₂ ⟨k, hk⟩) A) c) * phase_sq ⟨k, hk⟩

/-! ### Parities. -/

theorem parity_insert {i k : Fin 24} (h : ¬k < i) (A : Finset (Fin 24)) : occupationParity i (insert k A) = occupationParity i A := by
  unfold occupationParity
  rw [filter_insert, ite_eq_right h]

theorem lt_b₂ (j : Fin 8) (k : Fin 24) : k < b₂ j ↔ k < b₁ j ∨ k = b₁ j := by
  rw [Fin.lt_def, Fin.lt_def, Fin.ext_iff]; simp only [b₁, b₂]; omega

theorem parity_next {j : Fin 8} {A : Finset (Fin 24)} (h : b₁ j ∉ A) : occupationParity (b₂ j) A = occupationParity (b₁ j) A := by
  unfold occupationParity
  have : A.filter (fun k => k < b₂ j) = A.filter (fun k => k < b₁ j) := filter_congr fun k hk => by
    rw [lt_b₂]; exact ⟨fun h' => h'.resolve_right fun e => h (e ▸ hk), Or.inl⟩
  rw [this]

theorem parity_occupied {j : Fin 8} {A : Finset (Fin 24)} (h : b₁ j ∉ A) : occupationParity (b₂ j) (insert (b₁ j) A) = -occupationParity (b₁ j) A := by
  have h1 : (insert (b₁ j) A).filter (fun k => k < b₂ j) = insert (b₁ j) (A.filter (fun k => k < b₁ j)) := by
    ext k
    simp only [mem_filter, mem_insert, lt_b₂]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩ <;> tauto
    · rintro (h1 | ⟨h1, h2⟩) <;> tauto
  have h2 := FCP.BFSSMSYPackedCarrier.paritySign_succ (A.filter (fun k => k < b₁ j)).card
  unfold occupationParity
  rw [h1, card_insert_of_notMem (by simp [h])]
  exact h2

theorem parity_sq (i : Fin 24) (A : Finset (Fin 24)) : occupationParity i A * occupationParity i A = 1 := by
  unfold occupationParity; split_ifs <;> ring

theorem toggle_in {i : Fin 24} {A : Finset (Fin 24)} (h : i ∉ A) : toggleOccupation i (insert i A) = A := by
  unfold toggleOccupation; rw [ite_eq_left (mem_insert_self i A), erase_insert h]
theorem toggle_out {i : Fin 24} {A : Finset (Fin 24)} (h : i ∉ A) : toggleOccupation i A = insert i A := by
  unfold toggleOccupation; rw [ite_eq_right h]

/-- The action of a mode on coordinate functions. -/
def act (i : Fin 24) (w : Finset (Fin 24) → ℂ) (c : Finset (Fin 24) → ℂ) : Finset (Fin 24) → ℂ := fun B => c (toggleOccupation i B) * w (toggleOccupation i B)

theorem b_ne (j : Fin 8) : b₁ j ≠ b₂ j := fun e => by have := congrArg Fin.val e; simp only [b₁, b₂] at this; omega
theorem b_not (j : Fin 8) : ¬b₂ j < b₁ j := by rw [Fin.lt_def]; simp only [b₁, b₂]; omega

theorem act_act {j : Fin 8} {A : Finset (Fin 24)} (h1 : b₁ j ∉ A) (h2 : b₂ j ∉ A) (w₁ w₂ : Finset (Fin 24) → ℂ) (c : Finset (Fin 24) → ℂ) :
    act (b₁ j) w₁ (act (b₂ j) w₂ c) (insert (b₁ j) A) = c (insert (b₂ j) A) * (w₂ (insert (b₂ j) A) * w₁ A) ∧
    act (b₁ j) w₁ (act (b₂ j) w₂ c) (insert (b₂ j) A) = c (insert (b₁ j) A) * (w₂ (insert (b₁ j) A) * w₁ (insert (b₁ j) (insert (b₂ j) A))) := by
  have h3 : b₁ j ∉ insert (b₂ j) A := by simp [b_ne j, h1]
  have h4 : b₂ j ∉ insert (b₁ j) A := by simp [(b_ne j).symm, h2]
  unfold act
  rw [toggle_in h1, toggle_out h2, toggle_out h3, insert_comm, toggle_in h4]
  exact ⟨mul_assoc _ _ _, mul_assoc _ _ _⟩

theorem pair_even (j : Fin 8) : Turns j fun c => act (b₁ j) (occupationParity (b₁ j)) (act (b₂ j) (occupationParity (b₂ j)) c) := fun c A h1 h2 => by
  obtain ⟨p1, p2⟩ := act_act h1 h2 (occupationParity (b₁ j)) (occupationParity (b₂ j)) c
  beta_reduce
  rw [p1, p2, parity_insert (lt_irrefl _), parity_next h1, parity_sq, parity_occupied h1, parity_insert (lt_irrefl _), parity_insert (b_not j), neg_mul, parity_sq]
  exact ⟨mul_one _, mul_neg_one _⟩

theorem pair_odd (j : Fin 8) : Turns j fun c => act (b₁ j) (oddWeight (b₁ j)) (act (b₂ j) (oddWeight (b₂ j)) c) := fun c A h1 h2 => by
  obtain ⟨p1, p2⟩ := act_act h1 h2 (oddWeight (b₁ j)) (oddWeight (b₂ j)) c
  have h4 : b₂ j ∉ insert (b₁ j) A := by simp [(b_ne j).symm, h2]
  have hs := parity_sq (b₁ j) A
  beta_reduce
  rw [p1, p2]
  unfold oddWeight
  rw [ite_eq_left (mem_insert_self _ _), ite_eq_right h1, ite_eq_right h4, ite_eq_left (mem_insert_self _ _), parity_insert (lt_irrefl _), parity_next h1, parity_occupied h1, parity_insert (lt_irrefl _), parity_insert (b_not j)]
  constructor
  · linear_combination (-(c (insert (b₂ j) A)) * Complex.I ^ 2) * hs - c (insert (b₂ j) A) * Complex.I_sq
  · linear_combination (c (insert (b₁ j) A) * Complex.I ^ 2) * hs + c (insert (b₁ j) A) * Complex.I_sq

/-! ### The integer sum. -/

def toC (z : ℤ × ℤ) : ℂ := z.1 + z.2 * Complex.I

theorem toC_turn (j : Fin 8) (z : ℤ × ℤ) : toC (turnI (decide (4 ≤ j.val)) z) = phase j * toC z := by
  unfold turnI phase toC
  by_cases h : 4 ≤ j.val
  · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left h]; push_cast; linear_combination -(z.2 : ℂ) * Complex.I_sq
  · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, ite_eq_right h]; push_cast; linear_combination (z.2 : ℂ) * Complex.I_sq

theorem decode_add {m i a : ℕ} (hi : i < 24) (h : i < a) (hm : 2 ^ a ∣ m) : decodeNat 24 (m + 2 ^ i) = insert ⟨i, hi⟩ (decodeNat 24 m) := by
  obtain ⟨q, rfl⟩ := hm
  ext k
  rw [mem_decodeNat, mem_insert, mem_decodeNat, Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by norm_num) h), Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_iff, Fin.ext_iff]
  constructor
  · rintro (h1 | h1)
    · exact Or.inr h1
    · exact Or.inl h1.symm
  · rintro (h1 | h1)
    · exact Or.inr h1.symm
    · exact Or.inl h1

/-- The functional is the integer sum. -/
theorem L_tree {s : ℕ → ℤ} {c : Finset (Fin 24) → ℂ} (hc : ∀ n < 2 ^ 24, c (decodeNat 24 n) = (s n : ℂ)) (k : ℕ) (hk : k ≤ 8) : ∀ m, 2 ^ (3 * k) ∣ m → m + 2 ^ (3 * k) ≤ 2 ^ 24 →
    L k hk (decodeNat 24 m) c = toC (tree s k m) := by
  induction k with
  | zero => intro m _ hm; change c _ = _; rw [hc m (by simpa using hm)]; simp [tree, toC]
  | succ j ih =>
    intro m hd hm
    have e0 : 2 ^ (3 * (j + 1)) = 8 * 2 ^ (3 * j) := by rw [mul_add, pow_add]; ring
    have e1 : 2 ^ (3 * j + 1) = 2 * 2 ^ (3 * j) := by rw [pow_succ]; ring
    have e2 : 2 ^ (3 * j + 2) = 4 * 2 ^ (3 * j) := by rw [pow_add]; ring
    have hd' : 2 ^ (3 * j) ∣ m := (Dvd.intro_left 8 e0.symm).trans hd
    have h1 := ih (by omega) (m + 2 ^ (3 * j + 1)) (dvd_add hd' ⟨2, by rw [e1]; ring⟩) (by omega)
    have h2 := ih (by omega) (m + 2 ^ (3 * j + 2)) (dvd_add hd' ⟨4, by rw [e2]; ring⟩) (by omega)
    rw [decode_add (by omega) (by omega) hd] at h1 h2
    rw [L_succ]
    change L j _ (insert ⟨3 * j + 1, _⟩ _) c + phase ⟨j, hk⟩ * L j _ (insert ⟨3 * j + 2, _⟩ _) c = _
    rw [h1, h2, ← toC_turn ⟨j, hk⟩]
    simp only [tree, toC]
    push_cast; ring

#print axioms turned
#print axioms pair_even
#print axioms pair_odd
#print axioms L_tree
end
end FCP.TreeFunctional
