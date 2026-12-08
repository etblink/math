import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52SparseSupport

/-! A sparse record-sum representation of the frozen lookup decoder.
The ordering premise is explicit, and a maximal-size block is tested separately. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
open OAI.BFSSQuantum
open scoped BigOperators

open private lookupBlock in seedCoefficient

private def recordHexDigit (c : Char) : Nat :=
  if c ≤ '9' then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

/-- Decode each original six-character record, retaining the exact signed value. -/
def blockRecords : List Char → List (ℕ × ℤ)
  | a :: b :: c :: d :: e :: f :: tail =>
    ((((16 * recordHexDigit a + recordHexDigit b) * 16 + recordHexDigit c) * 16 +
      recordHexDigit d), Int.ofNat (16 * recordHexDigit e + recordHexDigit f) - 128) ::
      blockRecords tail
  | _ => []

/-- Exact coefficient of an index in a finite record list. -/
def recordSum (m : ℕ) (rs : List (ℕ × ℤ)) : ℤ :=
  (rs.map fun r => if m = r.1 then r.2 else 0).sum

private theorem recordSum_zero_of_lt (m : ℕ) (rs : List (ℕ × ℤ))
    (h : ∀ r ∈ rs, m < r.1) : recordSum m rs = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hn : m ≠ r.1 := ne_of_lt (h r (List.mem_cons.mpr (Or.inl rfl)))
    have ht : ∀ s ∈ rs, m < s.1 := fun s hs => h s (List.mem_cons.mpr (Or.inr hs))
    change (if m = r.1 then r.2 else 0) + recordSum m rs = 0
    rw [ite_eq_right hn, ih ht, add_zero]

/-- Strict ordering makes the early-exit lookup identical to the record sum.
No assumption about the particular frozen data is needed for this lemma. -/
theorem lookupBlock_eq_recordSum (m : ℕ) (xs : List Char)
    (h : (blockRecords xs).Pairwise (fun r s => r.1 < s.1)) :
    lookupBlock m xs = recordSum m (blockRecords xs) := by
  match xs with
  | a :: b :: c :: d :: e :: f :: tail =>
    let ix := ((16 * recordHexDigit a + recordHexDigit b) * 16 + recordHexDigit c) *
      16 + recordHexDigit d
    let z : ℤ := Int.ofNat (16 * recordHexDigit e + recordHexDigit f) - 128
    change ((ix, z) :: blockRecords tail).Pairwise (fun r s => r.1 < s.1) at h
    have hs := List.pairwise_cons.mp h
    have ht := lookupBlock_eq_recordSum m tail hs.2
    rw [lookupBlock]
    change (if m = ix then z else if m < ix then 0 else lookupBlock m tail) =
      (if m = ix then z else 0) + recordSum m (blockRecords tail)
    by_cases hm : m = ix
    · have hz := recordSum_zero_of_lt m (blockRecords tail) (fun r hr => by
        rw [hm]
        exact hs.1 r hr)
      rw [ite_eq_left hm, ite_eq_left hm, hz, add_zero]
    · rw [ite_eq_right hm, ite_eq_right hm, zero_add]
      by_cases hl : m < ix
      · have hz := recordSum_zero_of_lt m (blockRecords tail)
          (fun r hr => lt_trans hl (hs.1 r hr))
        rw [ite_eq_left hl, hz]
      · rw [ite_eq_right hl, ht]
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | [_, _, _, _] => rfl
  | [_, _, _, _, _] => rfl
termination_by xs.length
decreasing_by
  simp_wf
  omega

#print axioms lookupBlock_eq_recordSum

/-- A linear adjacent-order test suffices by transitivity of natural-number order. -/
def orderedBlock (b : ℕ) : Prop :=
  ((blockRecords (seedBlocks[b]?.getD "").toList).map Prod.fst).IsChain (· < ·)

theorem orderedBlock_pairwise (b : ℕ) (h : orderedBlock b) :
    (blockRecords (seedBlocks[b]?.getD "").toList).Pairwise (fun r s => r.1 < s.1) := by
  unfold orderedBlock at h
  have hp := List.isChain_iff_pairwise.mp h
  exact List.pairwise_map.mp hp

#print axioms orderedBlock_pairwise

/-- Sparse coefficient representation, using precisely the original block and suffix. -/
def recordSeed (m : Fin (2 ^ 24)) : ℤ :=
  recordSum (m.val % 65536) (blockRecords (seedBlocks[m.val / 65536]?.getD "").toList)

theorem seedCoefficient_eq_recordSeed (m : Fin (2 ^ 24))
    (h : orderedBlock (m.val / 65536)) :
    seedCoefficient m.val = recordSeed m := by
  unfold seedCoefficient recordSeed
  exact lookupBlock_eq_recordSum _ _ (orderedBlock_pairwise _ h)

#print axioms seedCoefficient_eq_recordSeed

/-- Exercise the adjacent-order certificate on an actual maximal-size block. -/
theorem fixedSeed_block41_order : orderedBlock 41 := by
  unfold orderedBlock
  -- Let the kernel check the decidable proof directly, without duplicate elaborator reduction.
  decide +kernel

#print axioms fixedSeed_block41_order

end FCP.BFSSFixed52
