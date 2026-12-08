import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52IntegerResidual
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52PackedSeed
import Batteries.Tactic.OpenPrivate

/-! Complete support enumeration from the frozen decoder, not an external list.
The output support includes every ordered row's two-bit image of the seed support. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSMSYPackedMask
open scoped BigOperators

open private lookupBlock in seedCoefficient

/-- Same digit formula as the frozen decoder. The equation-level change below
checks definitional equality against the original private implementation. -/
private def supportHexDigit (c : Char) : Nat :=
  if c ≤ '9' then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

/-- Every six-character record contributes its index, even if its value is zero. -/
def blockIndices : List Char → List ℕ
  | a :: b :: c :: d :: _ :: _ :: tail =>
    (((16 * supportHexDigit a + supportHexDigit b) * 16 + supportHexDigit c) * 16 + supportHexDigit d) ::
      blockIndices tail
  | _ => []

private theorem lookupBlock_zero_outside (m : ℕ) (xs : List Char)
    (h : m ∉ blockIndices xs) : lookupBlock m xs = 0 := by
  match xs with
  | a :: b :: c :: d :: e :: f :: tail =>
    rw [blockIndices] at h
    have hn : m ≠ ((16 * supportHexDigit a + supportHexDigit b) * 16 + supportHexDigit c) * 16 + supportHexDigit d :=
      fun hm => h (List.mem_cons.mpr (Or.inl hm))
    have ht : m ∉ blockIndices tail := fun hm => h (List.mem_cons.mpr (Or.inr hm))
    rw [lookupBlock]
    change (if m = ((16 * supportHexDigit a + supportHexDigit b) * 16 +
      supportHexDigit c) * 16 + supportHexDigit d then
        (Int.ofNat (16 * supportHexDigit e + supportHexDigit f) - 128)
      else if m < ((16 * supportHexDigit a + supportHexDigit b) * 16 +
        supportHexDigit c) * 16 + supportHexDigit d then 0
      else lookupBlock m tail) = 0
    rw [ite_eq_right hn]
    split
    · rfl
    · exact lookupBlock_zero_outside m tail ht
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | [_, _, _, _] => rfl
  | [_, _, _, _, _] => rfl
termination_by xs.length
decreasing_by simp_wf <;> omega

/-- All indices that can carry a nonzero coefficient within the 24-bit width. -/
def seedSupport : List ℕ :=
  (List.range 256).flatMap fun b =>
    (blockIndices (seedBlocks[b]?.getD "").toList).map fun j => 65536 * b + j

theorem seed_coefficient_zero_outside (m : Fin (2 ^ 24))
    (h : m.val ∉ seedSupport) : seedCoefficient m.val = 0 := by
  unfold seedCoefficient
  apply lookupBlock_zero_outside
  intro hm
  apply h
  unfold seedSupport
  apply List.mem_flatMap.mpr
  refine ⟨m.val / 65536, List.mem_range.mpr ?_, ?_⟩
  · have hb := m.isLt
    change m.val < 16777216 at hb
    omega
  · apply List.mem_map.mpr
    refine ⟨m.val % 65536, hm, ?_⟩
    omega

#print axioms seed_coefficient_zero_outside

/-- A single mode toggle is its own inverse, at every width. -/
theorem xorMask_twice {n : ℕ} (m : Fin (2 ^ n)) (i : Fin n) :
    xorMask (xorMask m i) i = m := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  change ((m.val ^^^ (2 ^ i.val)) ^^^ (2 ^ i.val)).testBit k = m.val.testBit k
  rw [Nat.testBit_xor, Nat.testBit_xor]
  cases m.val.testBit k <;> cases (2 ^ i.val : ℕ).testBit k <;> rfl

#print axioms xorMask_twice

/-- Include the forward image of every seed record under each of the 48 ordered rows.
Duplicates are permitted; no sorting or deduplication is trusted for coverage. -/
def planeOutputSupport (i : SpaceIndex) : List ℕ :=
  (List.finRange 24).flatMap fun b =>
    (List.finRange 2).flatMap fun e =>
      seedSupport.map fun n =>
        (n ^^^ (2 ^ (arithmeticPartner i (b, e)).1.val)) ^^^ (2 ^ b.val)

theorem predecessor_mem_output (i : SpaceIndex) (p : Source48Label)
    (m : Fin (2 ^ 24))
    (h : (xorMask (xorMask m p.1) (arithmeticPartner i p).1).val ∈ seedSupport) :
    m.val ∈ planeOutputSupport i := by
  let q := arithmeticPartner i p
  let prev := xorMask (xorMask m p.1) q.1
  have hflip : xorMask (xorMask prev q.1) p.1 = m := by
    dsimp only [prev]
    rw [xorMask_twice, xorMask_twice]
  unfold planeOutputSupport
  apply List.mem_flatMap.mpr
  refine ⟨p.1, by simp, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨p.2, by simp, ?_⟩
  apply List.mem_map.mpr
  exact ⟨prev.val, h, congrArg Fin.val hflip⟩

#print axioms predecessor_mem_output

private theorem residual_term_zero_outside (i : SpaceIndex) (p : Source48Label)
    (m : Fin (2 ^ 24)) (h : m.val ∉ planeOutputSupport i) :
    residualIntegerTerm (fun a => seedCoefficient a.val) i p m = 0 := by
  have hn : (xorMask (xorMask m p.1) (arithmeticPartner i p).1).val ∉ seedSupport :=
    fun hm => h (predecessor_mem_output i p m hm)
  have hz := seed_coefficient_zero_outside _ hn
  simp only [residualIntegerTerm, packedPairInteger, hz, zero_mul, mul_zero]

/-- Every occupation outside the generated forward support has zero residual. -/
theorem residual_zero_outside_support (i : SpaceIndex) (m : Fin (2 ^ 24))
    (h : m.val ∉ planeOutputSupport i) :
    residualReal (fun a => seedCoefficient a.val) i m = 0 ∧
      residualImag (fun a => seedCoefficient a.val) i m = 0 := by
  constructor
  · unfold residualReal
    apply Finset.sum_eq_zero
    intro p _
    rw [residual_term_zero_outside i p m h, zero_mul]
  · unfold residualImag
    apply Finset.sum_eq_zero
    intro p _
    rw [residual_term_zero_outside i p m h, zero_mul]

#print axioms residual_zero_outside_support

end FCP.BFSSFixed52
