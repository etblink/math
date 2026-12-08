import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52SeedRecords

/-! Stream the six-character records with a single numeric lower bound.
The Boolean checker is justified against the qualified record decoder, not an external list. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
open OAI.BFSSQuantum

private def checkHexDigit (c : Char) : Nat :=
  if c ≤ '9' then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

/-- The previous key is shifted by one, so zero is an admissible initial bound.
Reject incomplete records; only inspect the suffix, not the signed value. -/
def checkBlockFrom (prev : ℕ) : List Char → Bool
  | [] => true
  | a :: b :: c :: d :: _ :: _ :: tail =>
    let ix := ((16 * checkHexDigit a + checkHexDigit b) * 16 + checkHexDigit c) *
      16 + checkHexDigit d
    (decide (prev < ix + 1) && decide (ix < 65536)) && checkBlockFrom (ix + 1) tail
  | _ => false

/-- Every accepted record is in bounds and above the previous key; ordering
holds for the actual qualified decoder, including all of its signed values. -/
theorem checkBlockFrom_sound (prev : ℕ) (xs : List Char)
    (h : checkBlockFrom prev xs = true) :
    (blockRecords xs).Pairwise (fun r s => r.1 < s.1) ∧
      ∀ r ∈ blockRecords xs, prev < r.1 + 1 ∧ r.1 < 65536 := by
  match xs with
  | [] =>
    constructor
    · exact List.Pairwise.nil
    · simp [blockRecords]
  | a :: b :: c :: d :: e :: f :: tail =>
    let ix := ((16 * checkHexDigit a + checkHexDigit b) * 16 + checkHexDigit c) *
      16 + checkHexDigit d
    let z : ℤ := Int.ofNat (16 * checkHexDigit e + checkHexDigit f) - 128
    change ((decide (prev < ix + 1) && decide (ix < 65536)) &&
      checkBlockFrom (ix + 1) tail) = true at h
    have hc := Bool.and_eq_true.mp h
    have hc' := Bool.and_eq_true.mp hc.1
    have hprev : prev < ix + 1 := of_decide_eq_true hc'.1
    have hbound : ix < 65536 := of_decide_eq_true hc'.2
    have ht := checkBlockFrom_sound (ix + 1) tail hc.2
    change ((ix, z) :: blockRecords tail).Pairwise (fun r s => r.1 < s.1) ∧
      ∀ r ∈ (ix, z) :: blockRecords tail, prev < r.1 + 1 ∧ r.1 < 65536
    constructor
    · apply List.pairwise_cons.mpr
      refine ⟨?_, ht.1⟩
      intro r hr
      have hh := (ht.2 r hr).1
      change ix + 1 < r.1 + 1 at hh
      change ix < r.1
      omega
    · intro r hr
      rcases List.mem_cons.mp hr with he | he
      · subst r
        exact ⟨hprev, hbound⟩
      · have hh := ht.2 r he
        exact ⟨lt_trans hprev hh.1, hh.2⟩
  | [_] => simp [checkBlockFrom] at h
  | [_, _] => simp [checkBlockFrom] at h
  | [_, _, _] => simp [checkBlockFrom] at h
  | [_, _, _, _] => simp [checkBlockFrom] at h
  | [_, _, _, _, _] => simp [checkBlockFrom] at h
termination_by xs.length
decreasing_by
  simp_wf
  omega

#print axioms checkBlockFrom_sound

def blockCheck (b : ℕ) : Bool :=
  checkBlockFrom 0 (seedBlocks[b]?.getD "").toList

theorem blockCheck_sound (b : ℕ) (h : blockCheck b = true) :
    orderedBlock b ∧ ∀ r ∈ blockRecords (seedBlocks[b]?.getD "").toList,
      r.1 < 65536 := by
  have hc := checkBlockFrom_sound 0 (seedBlocks[b]?.getD "").toList h
  constructor
  · unfold orderedBlock
    exact List.isChain_iff_pairwise.mpr (List.pairwise_map.mpr hc.1)
  · intro r hr
    exact (hc.2 r hr).2

#print axioms blockCheck_sound

/-- Identical maximal block to P R2, now using a proof-producing Boolean scan. -/
theorem fixedSeed_block41_check : blockCheck 41 = true := by
  decide +kernel

#print axioms fixedSeed_block41_check

/-- Duplicated and descending suffixes, and truncated records, are rejected. -/
theorem blockCheck_negative_controls :
    checkBlockFrom 0 "000180000181".toList = false ∧
    checkBlockFrom 0 "000280000181".toList = false ∧
    checkBlockFrom 0 "00018".toList = false := by
  decide

#print axioms blockCheck_negative_controls

end FCP.BFSSFixed52
