import ChargeProjectors

/-! LOCAL CANDIDATE, not qualified. Finite identities of the literal gamma matrices, over the integers.

`fierz`: `Σ_{i<j} (γⁱγʲ)_{αβ}(γⁱγʲ)_{γδ} = P(αγ|βδ) - P(αδ|βγ)` with
`P(αβ|γδ) = Σᵢ γⁱ_{αβ}γⁱ_{γδ} + 3 δ_{αβ}δ_{γδ}`, for all `16⁴` spin quadruples.
Every gamma is a signed bit flip, so both sides vanish unless `α ⊕ β ⊕ γ ⊕ δ = 0`; the kernel evaluates
the remaining 4096 quadruples. -/

set_option maxRecDepth 100000

namespace FCP.GammaFierz
open FCP.ChargeProjectors Finset

/-- Sum over `i < j`. -/
def R (α β γ δ : Fin 16) : ℤ := ∑ i : Fin 9, ∑ j : Fin 9, if i < j then e2 i j α β * e2 i j γ δ else 0
def P (α β γ δ : Fin 16) : ℤ := ∑ i : Fin 9, e1 i α β * e1 i γ δ + 3 * ((if α = β then 1 else 0) * (if γ = δ then 1 else 0))

/-- The fourth index with vanishing parity. -/
def fourth (α β γ : Fin 16) : Fin 16 := ⟨(α.val ^^^ β.val ^^^ γ.val) % 16, Nat.mod_lt _ (by norm_num)⟩

theorem flip_one : ∀ i α γ : _, fourth α (tg i α) γ = tg i γ := by decide +kernel
theorem fourth_four : ∀ α β γ : _, fourth α γ (fourth α β γ) = β := by decide +kernel
theorem fourth_comm : ∀ α β γ : _, fourth α β γ = fourth α γ β ∧ fourth α γ α = γ := by decide +kernel
theorem flip_two (i j α γ) : fourth α (tg j (tg i α)) γ = tg j (tg i γ) := by
  revert i j α γ; decide +kernel

theorem e1_zero {i : Fin 9} {α β γ δ : Fin 16} (h : δ ≠ fourth α β γ) : e1 i α β * e1 i γ δ = 0 := by
  unfold e1
  by_cases a : tg i α = β
  · by_cases b : tg i γ = δ
    · exact absurd (by rw [← b, ← a, flip_one]) h
    · rw [ite_eq_right b, mul_zero]
  · rw [ite_eq_right a, zero_mul]

theorem e2_zero {i j : Fin 9} {α β γ δ : Fin 16} (h : δ ≠ fourth α β γ) : e2 i j α β * e2 i j γ δ = 0 := by
  unfold e2
  by_cases a : tg j (tg i α) = β
  · by_cases b : tg j (tg i γ) = δ
    · exact absurd (by rw [← b, ← a, flip_two]) h
    · rw [ite_eq_right b, mul_zero]
  · rw [ite_eq_right a, zero_mul]

theorem R_zero {α β γ δ : Fin 16} (h : δ ≠ fourth α β γ) : R α β γ δ = 0 := by
  unfold R
  exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => by rw [e2_zero h]; split_ifs <;> rfl

theorem same_four : ∀ α γ : _, fourth α α γ = γ := by decide +kernel

theorem P_zero {α β γ δ : Fin 16} (h : δ ≠ fourth α β γ) : P α β γ δ = 0 := by
  unfold P
  rw [sum_eq_zero fun i _ => e1_zero h, zero_add]
  by_cases a : α = β
  · by_cases b : γ = δ
    · subst a b; exact absurd (same_four α γ).symm h
    · rw [ite_eq_right b]; ring
  · rw [ite_eq_right a]; ring

/-- The pairs `i < j` whose two flips combine to `k`. -/
def pairsAt (k : ℕ) : List (Fin 9 × Fin 9) :=
  ((List.finRange 9).flatMap fun i => (List.finRange 9).map fun j => (i, j)).filter fun p =>
    p.1 < p.2 && ((tg p.2 (tg p.1 0)).val == k)

/-- The same pairs, evaluated once. -/
def table : List (List (Fin 9 × Fin 9)) := [[],
  [(0, 7), (1, 3), (2, 5), (4, 6)],
  [(0, 1), (2, 4), (3, 7), (5, 6)],
  [(0, 3), (1, 7), (2, 6), (4, 5)],
  [(0, 6), (1, 5), (2, 3), (4, 7)],
  [(0, 4), (1, 2), (3, 5), (6, 7)],
  [(0, 5), (1, 6), (2, 7), (3, 4)],
  [(0, 2), (1, 4), (3, 6), (5, 7)],
  [(7, 8)],
  [(0, 8)],
  [(3, 8)],
  [(1, 8)],
  [(4, 8)],
  [(6, 8)],
  [(2, 8)],
  [(5, 8)]]

theorem table_eq : ∀ k : Fin 16, pairsAt k.val = table.getD k.val [] := by decide +kernel

theorem flip_zero : ∀ a b i j : _, tg j (tg i a) = b ↔ (tg j (tg i 0)).val = a.val ^^^ b.val := by
  intro a b i j; revert i j a b; decide +kernel

theorem R_list (α β γ δ : Fin 16) :
    R α β γ δ = ((table.getD (α.val ^^^ β.val) []).map fun p => e2 p.1 p.2 α β * e2 p.1 p.2 γ δ).sum := by
  have hk : α.val ^^^ β.val < 16 := Nat.xor_lt_two_pow (n := 4) α.isLt β.isLt
  rw [← table_eq ⟨_, hk⟩]
  have h : ∀ L : List (Fin 9 × Fin 9), ((L.filter fun p => p.1 < p.2 && ((tg p.2 (tg p.1 0)).val == α.val ^^^ β.val)).map
      fun p => e2 p.1 p.2 α β * e2 p.1 p.2 γ δ).sum = (L.map fun p => if p.1 < p.2 then e2 p.1 p.2 α β * e2 p.1 p.2 γ δ else 0).sum := fun L => by
    induction L with
    | nil => rfl
    | cons p L ih =>
      rw [List.map_cons, List.sum_cons, ← ih, List.filter_cons]
      by_cases h1 : p.1 < p.2
      · by_cases h2 : (tg p.2 (tg p.1 0)).val = α.val ^^^ β.val
        · simp [h1, h2]
        · have : e2 p.1 p.2 α β = 0 := by unfold e2; rw [ite_eq_right fun e => h2 ((flip_zero _ _ _ _).mp e)]
          simp [h2, this]
      · simp [h1]
  unfold pairsAt
  rw [h]
  unfold R
  simp only [Fin.sum_univ_def, List.map_flatMap, List.map_map, Function.comp_def]
  rw [List.flatMap_def, List.sum_flatten, List.map_map]
  rfl

theorem core0 : ∀ β γ : Fin 16, ((table.getD (0 ^^^ β.val) []).map fun p => e2 p.1 p.2 0 β * e2 p.1 p.2 γ (fourth 0 β γ)).sum =
    P 0 γ β (fourth 0 β γ) - P 0 (fourth 0 β γ) β γ := by decide +kernel
theorem core1 : ∀ β γ : Fin 16, ((table.getD (1 ^^^ β.val) []).map fun p => e2 p.1 p.2 1 β * e2 p.1 p.2 γ (fourth 1 β γ)).sum =
    P 1 γ β (fourth 1 β γ) - P 1 (fourth 1 β γ) β γ := by decide +kernel
theorem core2 : ∀ β γ : Fin 16, ((table.getD (2 ^^^ β.val) []).map fun p => e2 p.1 p.2 2 β * e2 p.1 p.2 γ (fourth 2 β γ)).sum =
    P 2 γ β (fourth 2 β γ) - P 2 (fourth 2 β γ) β γ := by decide +kernel
theorem core3 : ∀ β γ : Fin 16, ((table.getD (3 ^^^ β.val) []).map fun p => e2 p.1 p.2 3 β * e2 p.1 p.2 γ (fourth 3 β γ)).sum =
    P 3 γ β (fourth 3 β γ) - P 3 (fourth 3 β γ) β γ := by decide +kernel
theorem core4 : ∀ β γ : Fin 16, ((table.getD (4 ^^^ β.val) []).map fun p => e2 p.1 p.2 4 β * e2 p.1 p.2 γ (fourth 4 β γ)).sum =
    P 4 γ β (fourth 4 β γ) - P 4 (fourth 4 β γ) β γ := by decide +kernel
theorem core5 : ∀ β γ : Fin 16, ((table.getD (5 ^^^ β.val) []).map fun p => e2 p.1 p.2 5 β * e2 p.1 p.2 γ (fourth 5 β γ)).sum =
    P 5 γ β (fourth 5 β γ) - P 5 (fourth 5 β γ) β γ := by decide +kernel
theorem core6 : ∀ β γ : Fin 16, ((table.getD (6 ^^^ β.val) []).map fun p => e2 p.1 p.2 6 β * e2 p.1 p.2 γ (fourth 6 β γ)).sum =
    P 6 γ β (fourth 6 β γ) - P 6 (fourth 6 β γ) β γ := by decide +kernel
theorem core7 : ∀ β γ : Fin 16, ((table.getD (7 ^^^ β.val) []).map fun p => e2 p.1 p.2 7 β * e2 p.1 p.2 γ (fourth 7 β γ)).sum =
    P 7 γ β (fourth 7 β γ) - P 7 (fourth 7 β γ) β γ := by decide +kernel
theorem core8 : ∀ β γ : Fin 16, ((table.getD (8 ^^^ β.val) []).map fun p => e2 p.1 p.2 8 β * e2 p.1 p.2 γ (fourth 8 β γ)).sum =
    P 8 γ β (fourth 8 β γ) - P 8 (fourth 8 β γ) β γ := by decide +kernel
theorem core9 : ∀ β γ : Fin 16, ((table.getD (9 ^^^ β.val) []).map fun p => e2 p.1 p.2 9 β * e2 p.1 p.2 γ (fourth 9 β γ)).sum =
    P 9 γ β (fourth 9 β γ) - P 9 (fourth 9 β γ) β γ := by decide +kernel
theorem core10 : ∀ β γ : Fin 16, ((table.getD (10 ^^^ β.val) []).map fun p => e2 p.1 p.2 10 β * e2 p.1 p.2 γ (fourth 10 β γ)).sum =
    P 10 γ β (fourth 10 β γ) - P 10 (fourth 10 β γ) β γ := by decide +kernel
theorem core11 : ∀ β γ : Fin 16, ((table.getD (11 ^^^ β.val) []).map fun p => e2 p.1 p.2 11 β * e2 p.1 p.2 γ (fourth 11 β γ)).sum =
    P 11 γ β (fourth 11 β γ) - P 11 (fourth 11 β γ) β γ := by decide +kernel
theorem core12 : ∀ β γ : Fin 16, ((table.getD (12 ^^^ β.val) []).map fun p => e2 p.1 p.2 12 β * e2 p.1 p.2 γ (fourth 12 β γ)).sum =
    P 12 γ β (fourth 12 β γ) - P 12 (fourth 12 β γ) β γ := by decide +kernel
theorem core13 : ∀ β γ : Fin 16, ((table.getD (13 ^^^ β.val) []).map fun p => e2 p.1 p.2 13 β * e2 p.1 p.2 γ (fourth 13 β γ)).sum =
    P 13 γ β (fourth 13 β γ) - P 13 (fourth 13 β γ) β γ := by decide +kernel
theorem core14 : ∀ β γ : Fin 16, ((table.getD (14 ^^^ β.val) []).map fun p => e2 p.1 p.2 14 β * e2 p.1 p.2 γ (fourth 14 β γ)).sum =
    P 14 γ β (fourth 14 β γ) - P 14 (fourth 14 β γ) β γ := by decide +kernel
theorem core15 : ∀ β γ : Fin 16, ((table.getD (15 ^^^ β.val) []).map fun p => e2 p.1 p.2 15 β * e2 p.1 p.2 γ (fourth 15 β γ)).sum =
    P 15 γ β (fourth 15 β γ) - P 15 (fourth 15 β γ) β γ := by decide +kernel

theorem fierz_core (α β γ : Fin 16) : R α β γ (fourth α β γ) = P α γ β (fourth α β γ) - P α (fourth α β γ) β γ := by
  rw [R_list]
  fin_cases α
  · exact core0 β γ
  · exact core1 β γ
  · exact core2 β γ
  · exact core3 β γ
  · exact core4 β γ
  · exact core5 β γ
  · exact core6 β γ
  · exact core7 β γ
  · exact core8 β γ
  · exact core9 β γ
  · exact core10 β γ
  · exact core11 β γ
  · exact core12 β γ
  · exact core13 β γ
  · exact core14 β γ
  · exact core15 β γ
/-- **The Fierz identity**, all `16⁴` quadruples. -/
theorem fierz (α β γ δ : Fin 16) : R α β γ δ = P α γ β δ - P α δ β γ := by
  by_cases h : δ = fourth α β γ
  · rw [h]; exact fierz_core α β γ
  · have h1 : δ ≠ fourth α γ β := by rw [← (fourth_comm α β γ).1]; exact h
    have h2 : γ ≠ fourth α δ β := fun e => h (by rw [e]; exact (fourth_four α δ β).symm)
    rw [R_zero h, P_zero h1, P_zero h2, sub_zero]

/-- `Σ P(αβ|βα) = 192` and `Σ R(αβ|βα) = -576`. -/
theorem P_trace : ∑ α, ∑ β, P α β β α = 192 := by decide +kernel
theorem R_trace : ∑ α, ∑ β, R α β β α = -576 := by
  simp only [R_list]
  decide +kernel

#print axioms fierz

end FCP.GammaFierz
