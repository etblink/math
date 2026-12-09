import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52SourcePilot

/-! Exact output-block partition. For each row, the two XOR toggles determine
one input block for an arbitrary output block. No contributions are discarded
on the basis of external arithmetic. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A
open FCP.BFSSMSYPackedMask
open scoped BigOperators

def occupationBlock (m : Occupation) : Fin 256 :=
  ⟨m.val / 65536, by
    have hm := m.isLt
    change m.val < 16777216 at hm
    omega⟩

def blockAnchor (b : Fin 256) : Occupation :=
  ⟨65536 * b.val, by
    have hb := b.isLt
    change 65536 * b.val < 16777216
    omega⟩

def sourceBucket (i : SpaceIndex) (p : Source48Label) (b : Fin 256) : Fin 256 :=
  occupationBlock (rowPredecessor i p (blockAnchor b))

/-- Division by 2^16 commutes with XOR, so the low bits cannot change the source block. -/
theorem predecessor_block (i : SpaceIndex) (p : Source48Label)
    (m : Occupation) (b : Fin 256) (hb : occupationBlock m = b) :
    occupationBlock (rowPredecessor i p m) = sourceBucket i p b := by
  have hv : m.val / 2 ^ 16 = b.val := congrArg Fin.val hb
  have ha : (65536 * b.val) / 2 ^ 16 = b.val := by
    change (65536 * b.val) / 65536 = b.val
    omega
  apply Fin.ext
  change ((m.val ^^^ (2 ^ p.1.val)) ^^^ (2 ^ (arithmeticPartner i p).1.val)) / 2 ^ 16 =
    (((65536 * b.val) ^^^ (2 ^ p.1.val)) ^^^ (2 ^ (arithmeticPartner i p).1.val)) / 2 ^ 16
  simp only [Nat.xor_div_two_pow, hv, ha]

#print axioms predecessor_block

theorem globalBlockRecord_block (c : Fin 256) (r : OccupationRecord)
    (hr : r ∈ globalBlockRecords c)
    (hbound : ∀ s ∈ blockRecords (seedBlocks[c.val]?.getD "").toList, s.1 < 65536) :
    r.1.val / 65536 = c.val := by
  unfold globalBlockRecords at hr
  obtain ⟨s, hs, he⟩ := List.mem_map.mp hr
  rw [← he]
  change (globalizeRecord c s).1.val / 65536 = c.val
  rw [globalizeRecord_key c s (hbound s hs)]
  have h := hbound s hs
  omega

#print axioms globalBlockRecord_block

private theorem forwardRecordRow_zero_of_no_destination
    (rs : List OccupationRecord) (i : SpaceIndex) (p : Source48Label) (m : Occupation)
    (h : ∀ r ∈ rs, rowDestination i p r.1 ≠ m) :
    forwardRecordRow rs i p m = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hr := h r (List.mem_cons.mpr (Or.inl rfl))
    have ht : ∀ s ∈ rs, rowDestination i p s.1 ≠ m := fun s hs =>
      h s (List.mem_cons.mpr (Or.inr hs))
    change forwardRecordContribution i p m r + forwardRecordRow rs i p m = 0
    rw [ih ht]
    simp only [forwardRecordContribution, ite_eq_right hr, add_zero]

/-- All other input blocks are identically zero at the requested destination. -/
theorem forwardRecordRow_other_block (i : SpaceIndex) (p : Source48Label)
    (m : Occupation) (b c : Fin 256) (hb : occupationBlock m = b)
    (hc : c ≠ sourceBucket i p b)
    (hbound : ∀ s ∈ blockRecords (seedBlocks[c.val]?.getD "").toList, s.1 < 65536) :
    forwardRecordRow (globalBlockRecords c) i p m = 0 := by
  apply forwardRecordRow_zero_of_no_destination
  intro r hr he
  have hpre := (rowDestination_eq_iff i p r.1 m).mp he
  have hk := globalBlockRecord_block c r hr hbound
  rw [hpre] at hk
  have hp := congrArg Fin.val (predecessor_block i p m b hb)
  change (rowPredecessor i p m).val / 65536 = (sourceBucket i p b).val at hp
  exact hc (Fin.ext (hk.symm.trans hp))

#print axioms forwardRecordRow_other_block

/-- Enumerate the actual 48 ordered rows, each from its unique source block. -/
def bucketPhaseRecords (b : Fin 256) (i : SpaceIndex) (phase : ℕ → ℤ) : List (ℕ × ℤ) :=
  (List.finRange 24).flatMap fun j =>
    (List.finRange 2).flatMap fun e =>
      rowPhaseRecords (globalBlockRecords (sourceBucket i (j,e) b)) i (j,e)
        (phase (residualPhase i (j,e)))

theorem bucketPhaseRecords_bounded (b : Fin 256) (i : SpaceIndex) (phase : ℕ → ℤ) :
    ∀ r ∈ bucketPhaseRecords b i phase, r.1 < 2 ^ 24 := by
  intro r hr
  unfold bucketPhaseRecords at hr
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hr
  obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hj
  exact rowPhaseRecords_bounded (globalBlockRecords (sourceBucket i (j,e) b))
    i (j,e) (phase (residualPhase i (j,e))) r he

#print axioms bucketPhaseRecords_bounded

theorem bucketPhaseRecords_sum (b : Fin 256) (i : SpaceIndex) (phase : ℕ → ℤ)
    (m : Occupation) :
    SparseAccumulator.keyedSum (bucketPhaseRecords b i phase) m.val =
      ∑ p : Source48Label, forwardRecordRow
        (globalBlockRecords (sourceBucket i p b)) i p m * phase (residualPhase i p) := by
  unfold bucketPhaseRecords
  rw [SparseAccumulator.keyedSum_flatMap, ← Fin.sum_univ_def, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [SparseAccumulator.keyedSum_flatMap, ← Fin.sum_univ_def]
  apply Finset.sum_congr rfl
  intro e _
  exact rowPhaseRecords_sum (globalBlockRecords (sourceBucket i (j,e) b))
    i (j,e) (phase (residualPhase i (j,e))) m

#print axioms bucketPhaseRecords_sum

theorem bucketPhase_full_sum (b : Fin 256) (i : SpaceIndex) (phase : ℕ → ℤ)
    (m : Occupation) (hb : occupationBlock m = b)
    (hbound : ∀ c : Fin 256, ∀ s ∈ blockRecords (seedBlocks[c.val]?.getD "").toList,
      s.1 < 65536) :
    SparseAccumulator.keyedSum (bucketPhaseRecords b i phase) m.val =
      ∑ c : Fin 256, ∑ p : Source48Label,
        forwardRecordRow (globalBlockRecords c) i p m * phase (residualPhase i p) := by
  rw [bucketPhaseRecords_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  symm
  rw [Finset.sum_eq_single (sourceBucket i p b)]
  · intro c _ hc
    rw [forwardRecordRow_other_block i p m b c hb hc (hbound c), zero_mul]
  · intro h
    exact (h (Finset.mem_univ _)).elim

#print axioms bucketPhase_full_sum

def bucketPhaseZero (b : Fin 256) (i : SpaceIndex) (phase : ℕ → ℤ) : Bool :=
  SparseAccumulator.allZero
    (SparseAccumulator.insertMany 24 .empty (bucketPhaseRecords b i phase))

theorem bucketPhaseZero_sound (b : Fin 256) (i : SpaceIndex) (phase : ℕ → ℤ)
    (h : bucketPhaseZero b i phase = true)
    (m : Occupation) (hb : occupationBlock m = b)
    (hbound : ∀ c : Fin 256, ∀ s ∈ blockRecords (seedBlocks[c.val]?.getD "").toList,
      s.1 < 65536) :
    (∑ c : Fin 256, ∑ p : Source48Label,
      forwardRecordRow (globalBlockRecords c) i p m * phase (residualPhase i p)) = 0 := by
  rw [← bucketPhase_full_sum b i phase m hb hbound]
  exact SparseAccumulator.zero_certificate 24 _ (bucketPhaseRecords_bounded b i phase)
    h m.val m.isLt

#print axioms bucketPhaseZero_sound

/-- First complete actual output bucket, real and imaginary channels in two planes.
The kernel must evaluate all selected original contributions, not a donated result. -/
theorem bucket0_real7_zero : bucketPhaseZero 0 7 phaseReal = true := by
  decide +kernel

#print axioms bucket0_real7_zero

theorem bucket0_imag0_zero : bucketPhaseZero 0 0 phaseImag = true := by
  decide +kernel

#print axioms bucket0_imag0_zero

end FCP.BFSSFixed52
