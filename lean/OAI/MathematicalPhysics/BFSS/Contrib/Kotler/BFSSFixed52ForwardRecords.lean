import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52SeedRecords

/-! Forward sparse contribution bridge for the exact original integer residual.
Record multiplicities are retained; no sorting, deduplication or external arithmetic is trusted. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A
open FCP.BFSSMSYPackedMask
open scoped BigOperators

abbrev Occupation := Fin (2 ^ 24)
abbrev OccupationRecord := Occupation × ℤ

def rowPredecessor (i : SpaceIndex) (p : Source48Label) (m : Occupation) : Occupation :=
  xorMask (xorMask m p.1) (arithmeticPartner i p).1

def rowDestination (i : SpaceIndex) (p : Source48Label) (n : Occupation) : Occupation :=
  xorMask (xorMask n (arithmeticPartner i p).1) p.1

theorem rowPredecessor_destination (i : SpaceIndex) (p : Source48Label) (n : Occupation) :
    rowPredecessor i p (rowDestination i p n) = n := by
  unfold rowPredecessor rowDestination
  rw [xorMask_twice, xorMask_twice]

#print axioms rowPredecessor_destination

theorem rowDestination_predecessor (i : SpaceIndex) (p : Source48Label) (m : Occupation) :
    rowDestination i p (rowPredecessor i p m) = m := by
  unfold rowDestination rowPredecessor
  rw [xorMask_twice, xorMask_twice]

#print axioms rowDestination_predecessor

theorem rowDestination_eq_iff (i : SpaceIndex) (p : Source48Label) (n m : Occupation) :
    rowDestination i p n = m ↔ n = rowPredecessor i p m := by
  constructor
  · intro h
    rw [← h, rowPredecessor_destination]
  · intro h
    rw [h, rowDestination_predecessor]

#print axioms rowDestination_eq_iff

/-- Sign of a forward contribution, with the rightmost Majorana acting first. -/
def rowForwardWeight (i : SpaceIndex) (p : Source48Label) (n : Occupation) : ℤ :=
  let q := arithmeticPartner i p
  arithmeticRowSign i p *
    packedIntegerSign n (q.1.val + q.2.val) *
    packedIntegerSign (xorMask n q.1) (p.1.val + p.2.val)

def occupationRecordSeed (rs : List OccupationRecord) (m : Occupation) : ℤ :=
  (rs.map fun r => if r.1 = m then r.2 else 0).sum

def forwardRecordContribution (i : SpaceIndex) (p : Source48Label)
    (m : Occupation) (r : OccupationRecord) : ℤ :=
  if rowDestination i p r.1 = m then r.2 * rowForwardWeight i p r.1 else 0

def forwardRecordRow (rs : List OccupationRecord) (i : SpaceIndex)
    (p : Source48Label) (m : Occupation) : ℤ :=
  (rs.map (forwardRecordContribution i p m)).sum

private theorem residualIntegerTerm_weight (f : Occupation → ℤ)
    (i : SpaceIndex) (p : Source48Label) (m : Occupation) :
    residualIntegerTerm f i p m =
      f (rowPredecessor i p m) * rowForwardWeight i p (rowPredecessor i p m) := by
  unfold residualIntegerTerm packedPairInteger rowForwardWeight rowPredecessor
  dsimp only
  rw [xorMask_twice]
  ring

private theorem forwardRecordRow_weight (rs : List OccupationRecord)
    (i : SpaceIndex) (p : Source48Label) (m : Occupation) :
    forwardRecordRow rs i p m =
      occupationRecordSeed rs (rowPredecessor i p m) *
        rowForwardWeight i p (rowPredecessor i p m) := by
  induction rs with
  | nil => simp [forwardRecordRow, occupationRecordSeed]
  | cons r rs ih =>
    change forwardRecordContribution i p m r + forwardRecordRow rs i p m =
      ((if r.1 = rowPredecessor i p m then r.2 else 0) +
        occupationRecordSeed rs (rowPredecessor i p m)) *
          rowForwardWeight i p (rowPredecessor i p m)
    rw [ih]
    unfold forwardRecordContribution
    by_cases h : r.1 = rowPredecessor i p m
    · have hd : rowDestination i p r.1 = m :=
        (rowDestination_eq_iff i p r.1 m).mpr h
      rw [ite_eq_left hd, ite_eq_left h, h]
      ring
    · have hd : rowDestination i p r.1 ≠ m :=
        fun he => h ((rowDestination_eq_iff i p r.1 m).mp he)
      simp only [ite_eq_right hd, ite_eq_right h, zero_add]

theorem residualIntegerTerm_eq_forwardRecordRow (rs : List OccupationRecord)
    (i : SpaceIndex) (p : Source48Label) (m : Occupation) :
    residualIntegerTerm (occupationRecordSeed rs) i p m = forwardRecordRow rs i p m := by
  rw [residualIntegerTerm_weight, forwardRecordRow_weight]

#print axioms residualIntegerTerm_eq_forwardRecordRow

/-- The actual 24-bit key from one frozen block and its original 16-bit suffix.
Modulo is inert when the certified block bound holds. -/
def globalizeRecord (b : Fin 256) (r : ℕ × ℤ) : OccupationRecord :=
  (⟨(65536 * b.val + r.1) % (2 ^ 24), Nat.mod_lt _ (by decide)⟩, r.2)

def globalBlockRecords (b : Fin 256) : List OccupationRecord :=
  (blockRecords (seedBlocks[b.val]?.getD "").toList).map (globalizeRecord b)

theorem globalizeRecord_key (b : Fin 256) (r : ℕ × ℤ) (hr : r.1 < 65536) :
    (globalizeRecord b r).1.val = 65536 * b.val + r.1 := by
  have hb := b.isLt
  apply Nat.mod_eq_of_lt
  change 65536 * b.val + r.1 < 16777216
  omega

#print axioms globalizeRecord_key

private theorem globalizeRecord_eq_iff (b : Fin 256) (r : ℕ × ℤ)
    (m : Occupation) (hr : r.1 < 65536) :
    (globalizeRecord b r).1 = m ↔
      b.val = m.val / 65536 ∧ r.1 = m.val % 65536 := by
  constructor
  · intro h
    have hk := congrArg Fin.val h
    rw [globalizeRecord_key b r hr] at hk
    omega
  · rintro ⟨hb, hs⟩
    apply Fin.ext
    rw [globalizeRecord_key b r hr, hb, hs]
    omega

private theorem occupationRecordSeed_globalize (b : Fin 256) (rs : List (ℕ × ℤ))
    (hbound : ∀ r ∈ rs, r.1 < 65536) (m : Occupation) :
    occupationRecordSeed (rs.map (globalizeRecord b)) m =
      if b.val = m.val / 65536 then recordSum (m.val % 65536) rs else 0 := by
  induction rs with
  | nil =>
    simp [occupationRecordSeed, recordSum]
  | cons r rs ih =>
    have hr := hbound r (List.mem_cons.mpr (Or.inl rfl))
    have ht : ∀ s ∈ rs, s.1 < 65536 := fun s hs =>
      hbound s (List.mem_cons.mpr (Or.inr hs))
    change (if (globalizeRecord b r).1 = m then r.2 else 0) +
      occupationRecordSeed (rs.map (globalizeRecord b)) m =
      if b.val = m.val / 65536 then
        (if m.val % 65536 = r.1 then r.2 else 0) +
          recordSum (m.val % 65536) rs else 0
    rw [ih ht]
    have he := globalizeRecord_eq_iff b r m hr
    by_cases hb : b.val = m.val / 65536
    · by_cases hs : m.val % 65536 = r.1
      · have hd : (globalizeRecord b r).1 = m := he.mpr ⟨hb, hs.symm⟩
        simp only [ite_eq_left hd, ite_eq_left hb, ite_eq_left hs]
      · have hd : (globalizeRecord b r).1 ≠ m := fun h => hs (he.mp h).2.symm
        simp only [ite_eq_right hd, ite_eq_left hb, ite_eq_right hs]
    · have hd : (globalizeRecord b r).1 ≠ m := fun h => hb (he.mp h).1
      simp only [ite_eq_right hd, ite_eq_right hb, zero_add]

/-- All 256 blocks as a sparse coefficient function, with no decoder lookup per row. -/
def globalRecordSeed (m : Occupation) : ℤ :=
  ∑ b : Fin 256, occupationRecordSeed (globalBlockRecords b) m

theorem globalRecordSeed_eq_recordSeed (m : Occupation)
    (hbound : ∀ b : Fin 256, ∀ r ∈ blockRecords (seedBlocks[b.val]?.getD "").toList,
      r.1 < 65536) :
    globalRecordSeed m = recordSeed m := by
  have hm := m.isLt
  change m.val < 16777216 at hm
  let b : Fin 256 := ⟨m.val / 65536, by omega⟩
  have he (c : Fin 256) :
      occupationRecordSeed (globalBlockRecords c) m =
        if c.val = m.val / 65536 then
          recordSum (m.val % 65536) (blockRecords (seedBlocks[c.val]?.getD "").toList)
        else 0 :=
    occupationRecordSeed_globalize c _ (hbound c) m
  unfold globalRecordSeed
  rw [Finset.sum_eq_single b]
  · exact (he b).trans (ite_eq_left (show b.val = m.val / 65536 from rfl))
  · intro c _ hc
    have hn : c.val ≠ m.val / 65536 := fun h => hc (Fin.ext h)
    rw [he c, ite_eq_right hn]
  · intro h
    exact (h (Finset.mem_univ b)).elim

#print axioms globalRecordSeed_eq_recordSeed

/-- The original residual row is the sum of forward contributions from all blocks. -/
theorem residualIntegerTerm_global_forward (i : SpaceIndex) (p : Source48Label)
    (m : Occupation) :
    residualIntegerTerm globalRecordSeed i p m =
      ∑ b : Fin 256, forwardRecordRow (globalBlockRecords b) i p m := by
  rw [residualIntegerTerm_weight]
  unfold globalRecordSeed
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  exact (forwardRecordRow_weight (globalBlockRecords b) i p m).symm

#print axioms residualIntegerTerm_global_forward

/-- Real and imaginary coefficient sums in forward block-major order. -/
def forwardReal (i : SpaceIndex) (m : Occupation) : ℤ :=
  ∑ b : Fin 256, ∑ p : Source48Label,
    forwardRecordRow (globalBlockRecords b) i p m * phaseReal (residualPhase i p)

def forwardImag (i : SpaceIndex) (m : Occupation) : ℤ :=
  ∑ b : Fin 256, ∑ p : Source48Label,
    forwardRecordRow (globalBlockRecords b) i p m * phaseImag (residualPhase i p)

theorem residualReal_eq_forwardReal (i : SpaceIndex) (m : Occupation) :
    residualReal globalRecordSeed i m = forwardReal i m := by
  unfold residualReal forwardReal
  simp only [residualIntegerTerm_global_forward, Finset.sum_mul]
  rw [Finset.sum_comm]

#print axioms residualReal_eq_forwardReal

theorem residualImag_eq_forwardImag (i : SpaceIndex) (m : Occupation) :
    residualImag globalRecordSeed i m = forwardImag i m := by
  unfold residualImag forwardImag
  simp only [residualIntegerTerm_global_forward, Finset.sum_mul]
  rw [Finset.sum_comm]

#print axioms residualImag_eq_forwardImag

end FCP.BFSSFixed52
