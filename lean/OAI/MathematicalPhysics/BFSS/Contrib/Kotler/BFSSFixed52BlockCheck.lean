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
    have hc := Bool.and_eq_true_iff.mp h
    have hc' := Bool.and_eq_true_iff.mp hc.1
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

/-- Check a complete chunk with both its initial and final shifted keys. -/
def checkBlockTo (prev last : ℕ) : List Char → Bool
  | [] => decide (prev = last)
  | a :: b :: c :: d :: _ :: _ :: tail =>
    let ix := ((16 * checkHexDigit a + checkHexDigit b) * 16 + checkHexDigit c) *
      16 + checkHexDigit d
    (decide (prev < ix + 1) && decide (ix < 65536)) && checkBlockTo (ix + 1) last tail
  | _ => false

/-- A successful chunk transports the original checker to the next boundary. -/
theorem checkBlockTo_append (prev last : ℕ) (xs ys : List Char)
    (h : checkBlockTo prev last xs = true) :
    checkBlockFrom prev (xs ++ ys) = checkBlockFrom last ys := by
  match xs with
  | [] =>
    have hp : prev = last := of_decide_eq_true h
    subst last
    rfl
  | a :: b :: c :: d :: e :: f :: tail =>
    let ix := ((16 * checkHexDigit a + checkHexDigit b) * 16 + checkHexDigit c) *
      16 + checkHexDigit d
    change ((decide (prev < ix + 1) && decide (ix < 65536)) &&
      checkBlockTo (ix + 1) last tail) = true at h
    have hc := Bool.and_eq_true_iff.mp h
    have ht := checkBlockTo_append (ix + 1) last tail ys hc.2
    change ((decide (prev < ix + 1) && decide (ix < 65536)) &&
      checkBlockFrom (ix + 1) (tail ++ ys)) = checkBlockFrom last ys
    rw [hc.1, ht]
  | [_] => simp [checkBlockTo] at h
  | [_, _] => simp [checkBlockTo] at h
  | [_, _, _] => simp [checkBlockTo] at h
  | [_, _, _, _] => simp [checkBlockTo] at h
  | [_, _, _, _, _] => simp [checkBlockTo] at h
termination_by xs.length
decreasing_by
  simp_wf
  omega

#print axioms checkBlockTo_append

private theorem block41_chunk0 :
    checkBlockTo 0 5267 "124976125286126484128a8612918c130c84132154145186148986149276".toList = true := by
  decide +kernel

private theorem block41_chunk1 :
    checkBlockTo 5267 6437 "14a48415148415228a184c8a18618418945418a284190984191284192478".toList = true := by
  decide +kernel

private theorem block41_chunk2 :
    checkBlockTo 6437 9485 "22929a22a46623146623226624497a24528824647e248a88249188250c7e".toList = true := by
  decide +kernel

private theorem block41_chunk3 :
    checkBlockTo 9485 17045 "25217e28548d28628d288c8d28a18d290a8d29118d424c6642618d4294b4".toList = true := by
  decide +kernel

private theorem block41_chunk4 :
    checkBlockTo 17045 17682 "42a28d43098d43128d43246644548d44627b448c8d44a175450a7b451175".toList = true := by
  decide +kernel

private theorem block41_chunk5 :
    checkBlockTo 17682 31601 "48497e48527548648d488a75489184490c8d49217e76f08f77988f7b7059".toList = true := by
  decide +kernel

private theorem block41_chunk6 :
    checkBlockTo 31601 34951 "7ba8597cd87a7d686e7db09882837a8305b084437a85067a884586888650".toList = true := by
  decide +kernel

private theorem block41_chunk7 :
    checkBlockTo 34951 47954 "b6ca7bb6d17bb74c8bb7618bb7948db7a28dbacc73bae173bb4a8dbb518d".toList = true := by
  decide +kernel

private theorem block41_chunk8 :
    checkBlockTo 47954 48530 "bb899abb929abba44cbcd475bce275bd4982bd5282bd647cbd8a8dbd918d".toList = true := by
  decide +kernel

private theorem block41_chunk9 :
    checkBlockTo 48530 56141 "d6cc73d6e182d74a7bd75175d78973d79273d7a49adaca75dad184db4c73".toList = true := by
  decide +kernel

private theorem block41_chunk10 :
    checkBlockTo 56141 56738 "db618bdb94b4dba28ddcc982dcd28bdce473dd548ddd627bdd8c9adda173".toList = true := by
  decide +kernel

private theorem block41_chunk11 :
    checkBlockTo 56738 60133 "e6d48de6e27ee7498be75282e76473e78a84e79175eac973ead273eae49a".toList = true := by
  decide +kernel

private theorem block41_chunk12 :
    checkBlockTo 60133 60835 "eb5466eb628deb8c4ceba173ecca75ecd17bed4c73ed6185ed948deda275".toList = true := by
  decide +kernel

/-- Exact text correspondence with the frozen source, checked in Lean. -/
private theorem block41_text :
    (seedBlocks[41]?.getD "") =
      "124976125286126484128a8612918c130c84132154145186148986149276" ++
      "14a48415148415228a184c8a18618418945418a284190984191284192478" ++
      "22929a22a46623146623226624497a24528824647e248a88249188250c7e" ++
      "25217e28548d28628d288c8d28a18d290a8d29118d424c6642618d4294b4" ++
      "42a28d43098d43128d43246644548d44627b448c8d44a175450a7b451175" ++
      "48497e48527548648d488a75489184490c8d49217e76f08f77988f7b7059" ++
      "7ba8597cd87a7d686e7db09882837a8305b084437a85067a884586888650" ++
      "b6ca7bb6d17bb74c8bb7618bb7948db7a28dbacc73bae173bb4a8dbb518d" ++
      "bb899abb929abba44cbcd475bce275bd4982bd5282bd647cbd8a8dbd918d" ++
      "d6cc73d6e182d74a7bd75175d78973d79273d7a49adaca75dad184db4c73" ++
      "db618bdb94b4dba28ddcc982dcd28bdce473dd548ddd627bdd8c9adda173" ++
      "e6d48de6e27ee7498be75282e76473e78a84e79175eac973ead273eae49a" ++
      "eb5466eb628deb8c4ceba173ecca75ecd17bed4c73ed6185ed948deda275" ++ "" := by
  decide +kernel

/-- The entire maximal block, certified via thirteen aligned record chunks. -/
theorem fixedSeed_block41_check : blockCheck 41 = true := by
  unfold blockCheck
  simp only [block41_text, String.toList_append]
  rw [checkBlockTo_append _ _ _ _ block41_chunk0,
    checkBlockTo_append _ _ _ _ block41_chunk1,
    checkBlockTo_append _ _ _ _ block41_chunk2,
    checkBlockTo_append _ _ _ _ block41_chunk3,
    checkBlockTo_append _ _ _ _ block41_chunk4,
    checkBlockTo_append _ _ _ _ block41_chunk5,
    checkBlockTo_append _ _ _ _ block41_chunk6,
    checkBlockTo_append _ _ _ _ block41_chunk7,
    checkBlockTo_append _ _ _ _ block41_chunk8,
    checkBlockTo_append _ _ _ _ block41_chunk9,
    checkBlockTo_append _ _ _ _ block41_chunk10,
    checkBlockTo_append _ _ _ _ block41_chunk11,
    checkBlockTo_append _ _ _ _ block41_chunk12]

#print axioms fixedSeed_block41_check

/-- Duplicated and descending suffixes, and truncated records, are rejected. -/
theorem blockCheck_negative_controls :
    checkBlockFrom 0 "000180000181".toList = false ∧
    checkBlockFrom 0 "000280000181".toList = false ∧
    checkBlockFrom 0 "00018".toList = false := by
  decide

#print axioms blockCheck_negative_controls

end FCP.BFSSFixed52
