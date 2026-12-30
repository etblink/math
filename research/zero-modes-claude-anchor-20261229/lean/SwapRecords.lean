import AnchorSwap
import ListSquares

/-! The swapped seed as sparse records, block by block.

The seed is stored in 256 blocks: bits 16 to 23 select the block, bits 0 to 15 the position. Pairs 0
to 4 act inside a block. Pairs 5, 6, 7 act on the block number alone. So the contraction restricted
to block `b` needs the stored records of at most four blocks (`outB b`). `out_eq` proves
this for every mask, given that the stored blocks are ordered. Nothing is evaluated here. -/

set_option maxRecDepth 4096

namespace FCP.SwapRecords
open FCP.BFSSFixed52 FCP.AnchorSwap FCP.ListSquares
open scoped BigOperators

/-- Stored records of a block. -/
def recs (b : ℕ) : List (ℕ × ℤ) := blockRecords (seedBlocks[b]?.getD "").toList

/-- Exchange bits `a` and `b`, if they differ. -/
def flip2 (a b m : ℕ) : ℕ := (m ^^^ 2 ^ a) ^^^ 2 ^ b

/-- A pair inside the block, applied to a record list. -/
def lowPair (a b : ℕ) (g : ℤ) (L : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  L.filterMap fun r => if r.1.testBit a = r.1.testBit b then none
    else some (flip2 a b r.1, if r.1.testBit b then 2 * g * r.2 else -(2 * g * r.2))

/-- A pair acting on the block number. -/
def highPair (a b : ℕ) (g : ℤ) (blk : ℕ) : List (ℕ × ℤ) :=
  if blk.testBit a = blk.testBit b then []
  else (recs (flip2 a b blk)).map fun r => (r.1, if blk.testBit a then 2 * g * r.2 else -(2 * g * r.2))

/-- The contraction of the seed on block `b`. -/
def outB (b : ℕ) : List (ℕ × ℤ) :=
  lowPair 1 2 1 (recs b) ++ (lowPair 4 5 1 (recs b) ++ (lowPair 7 8 1 (recs b) ++
    (lowPair 10 11 1 (recs b) ++ (lowPair 13 14 (-1) (recs b) ++
      (highPair 0 1 (-1) b ++ (highPair 3 4 (-1) b ++ highPair 6 7 (-1) b))))))

theorem flip2_twice (a b m : ℕ) : flip2 a b (flip2 a b m) = m := by
  unfold flip2
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_xor]
  cases m.testBit k <;> cases (2 ^ a).testBit k <;> cases (2 ^ b).testBit k <;> rfl

theorem flip2_bits {a b : ℕ} (h : a ≠ b) (m : ℕ) :
    (flip2 a b m).testBit a = !m.testBit a ∧ (flip2 a b m).testBit b = !m.testBit b := by
  unfold flip2
  simp only [Nat.testBit_xor, Nat.testBit_two_pow, h, h.symm, decide_true, decide_false,
    Bool.xor_true, Bool.xor_false, and_self]

theorem rs_low {a b : ℕ} (hab : a ≠ b) (g : ℤ) (i : ℕ) (L : List (ℕ × ℤ)) :
    recordSum i (lowPair a b g L) = 2 * g * (bt i a - bt i b) * recordSum (flip2 a b i) L := by
  induction L with
  | nil => rw [rs_nil, mul_zero]; rfl
  | cons r L ih =>
    unfold lowPair at ih ⊢
    rw [rs_cons, mul_add, ← ih]
    have hi : (i = flip2 a b r.1) ↔ (flip2 a b i = r.1) :=
      ⟨fun h => by rw [h, flip2_twice], fun h => by rw [← h, flip2_twice]⟩
    by_cases h : r.1.testBit a = r.1.testBit b
    · rw [List.filterMap_cons_none (by simp only [h, ite_true])]
      by_cases e : flip2 a b i = r.1
      · have he := hi.mpr e
        have hz : bt i a - bt i b = 0 := by
          unfold bt; rw [he, (flip2_bits hab r.1).1, (flip2_bits hab r.1).2, h, sub_self]
        rw [hz]; ring
      · rw [ite_eq_right e]; ring
    · rw [List.filterMap_cons_some (b := (flip2 a b r.1, if r.1.testBit b then 2 * g * r.2 else -(2 * g * r.2)))
        (by simp only [h, ite_false]), rs_cons]
      refine congrArg (· + _) ?_
      by_cases e : flip2 a b i = r.1
      · have he := hi.mpr e
        rw [ite_eq_left e, ite_eq_left he]
        unfold bt; rw [he, (flip2_bits hab r.1).1, (flip2_bits hab r.1).2]
        cases ha : r.1.testBit a <;> cases hb : r.1.testBit b
        · exact absurd (ha.trans hb.symm) h
        · simp
        · simp
        · exact absurd (ha.trans hb.symm) h
      · rw [ite_eq_right e, ite_eq_right (fun h' => e (hi.mp h')), mul_zero]

theorem rs_scale (i : ℕ) (c : ℤ) (L : List (ℕ × ℤ)) :
    recordSum i (L.map fun r => (r.1, c * r.2)) = c * recordSum i L := by
  induction L with
  | nil => rw [List.map_nil, rs_nil, mul_zero]
  | cons r L ih => rw [List.map_cons, rs_cons, rs_cons, ih]; split_ifs <;> ring

theorem rs_high (a b : ℕ) (g : ℤ) (i blk : ℕ) :
    recordSum i (highPair a b g blk) = 2 * g * (bt blk a - bt blk b) * recordSum i (recs (flip2 a b blk)) := by
  unfold highPair bt
  cases ha : blk.testBit a <;> cases hb : blk.testBit b
  · simp [rs_nil]
  · have h := rs_scale i (-(2 * g)) (recs (flip2 a b blk))
    simp only [neg_mul] at h
    simp [h]
  · have h := rs_scale i (2 * g) (recs (flip2 a b blk))
    simp [h]
  · simp [rs_nil]

/-! ### Back to the mask -/

/-- The integer field of the contraction. -/
def swapSeed (m : ℕ) : ℤ := ∑ j : Fin 8, 2 * gs j.val * (bt m (3 * j.val + 1) - bt m (3 * j.val + 2)) *
  seedCoefficient (flip2 (3 * j.val + 1) (3 * j.val + 2) m)

theorem low_mask {a b : ℕ} (ha : a < 16) (hb : b < 16) (m : ℕ) :
    flip2 a b m % 65536 = flip2 a b (m % 65536) ∧ flip2 a b m / 65536 = m / 65536 := by
  have e : 65536 = 2 ^ 16 := by norm_num
  have h1 (k : ℕ) (hk : k < 16) : 2 ^ k < 2 ^ 16 := Nat.pow_lt_pow_right (by norm_num) hk
  unfold flip2
  rw [e, Nat.xor_mod_two_pow, Nat.xor_mod_two_pow, Nat.mod_eq_of_lt (h1 a ha), Nat.mod_eq_of_lt (h1 b hb),
    Nat.xor_div_two_pow, Nat.xor_div_two_pow, Nat.div_eq_of_lt (h1 a ha), Nat.div_eq_of_lt (h1 b hb),
    Nat.xor_zero, Nat.xor_zero]
  exact ⟨rfl, rfl⟩

theorem high_mask (a b m : ℕ) :
    flip2 (a + 16) (b + 16) m % 65536 = m % 65536 ∧
      flip2 (a + 16) (b + 16) m / 65536 = flip2 a b (m / 65536) := by
  have e : 65536 = 2 ^ 16 := by norm_num
  unfold flip2
  rw [e, Nat.xor_mod_two_pow, Nat.xor_mod_two_pow, Nat.xor_div_two_pow, Nat.xor_div_two_pow, pow_add,
    pow_add, Nat.mul_mod_left, Nat.mul_mod_left, Nat.mul_div_cancel _ (by norm_num),
    Nat.mul_div_cancel _ (by norm_num), Nat.xor_zero, Nat.xor_zero]
  exact ⟨rfl, rfl⟩

theorem bt_low {k : ℕ} (hk : k < 16) (m : ℕ) : bt (m % 65536) k = bt m k := by
  unfold bt
  rw [show 65536 = 2 ^ 16 by norm_num, Nat.testBit_mod_two_pow]
  simp [hk]

theorem bt_high (k m : ℕ) : bt (m / 65536) k = bt m (k + 16) := by
  unfold bt
  rw [show 65536 = 2 ^ 16 by norm_num, Nat.testBit_div_two_pow, Nat.add_comm]

/-- **Exact records of the swapped seed**, for every mask below `2²⁴`. -/
theorem out_eq (ho : ∀ b < 256, orderedBlock b) {m : ℕ} (hm : m < 256 * 65536) :
    swapSeed m = recordSum (m % 65536) (outB (m / 65536)) := by
  have hs (n : ℕ) (hn : n / 65536 < 256) : seedCoefficient n = recordSum (n % 65536) (recs (n / 65536)) :=
    seedCoefficient_eq_recordSeed ⟨n, by change n < 16777216; omega⟩ (ho _ hn)
  have hb : m / 65536 < 256 := by omega
  have hf {a b k : ℕ} (ha : a < 8) (hb' : b < 8) (hk : k < 256) : flip2 a b k < 256 := by
    exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hk (Nat.pow_lt_pow_right (by norm_num) ha))
      (Nat.pow_lt_pow_right (by norm_num) hb')
  have lo {a b : ℕ} (ha : a < 16) (hb' : b < 16) (hab : a ≠ b) (g : ℤ) :
      2 * g * (bt m a - bt m b) * seedCoefficient (flip2 a b m) =
        recordSum (m % 65536) (lowPair a b g (recs (m / 65536))) := by
    obtain ⟨h1, h2⟩ := low_mask ha hb' m
    rw [rs_low hab, bt_low ha, bt_low hb', hs _ (by rw [h2]; exact hb), h1, h2]
  have hi {a b : ℕ} (ha : a < 8) (hb' : b < 8) (g : ℤ) :
      2 * g * (bt m (a + 16) - bt m (b + 16)) * seedCoefficient (flip2 (a + 16) (b + 16) m) =
        recordSum (m % 65536) (highPair a b g (m / 65536)) := by
    obtain ⟨h1, h2⟩ := high_mask a b m
    rw [rs_high, bt_high, bt_high, hs _ (by rw [h2]; exact hf ha hb' hb), h1, h2]
  unfold swapSeed outB
  simp only [rs_append]
  rw [← lo (by norm_num) (by norm_num) (by norm_num), ← lo (by norm_num) (by norm_num) (by norm_num),
    ← lo (by norm_num) (by norm_num) (by norm_num), ← lo (by norm_num) (by norm_num) (by norm_num),
    ← lo (by norm_num) (by norm_num) (by norm_num), ← hi (by norm_num) (by norm_num),
    ← hi (by norm_num) (by norm_num), ← hi (by norm_num) (by norm_num), Fin.sum_univ_eight]
  simp only [add_assoc]
  rfl

#print axioms out_eq

end FCP.SwapRecords
