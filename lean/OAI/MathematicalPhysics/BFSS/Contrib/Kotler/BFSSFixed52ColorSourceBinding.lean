import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorExecutableEmitter
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52BlockCheck
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52OutputBucket

/-! Assemble executable, locally certified sectors and compare their literal
records by source blocks. No full-space enumeration or disjointness assumption. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
open OAI.BFSSQuantum FCP.BFSSMSYPackedColor
open scoped BigOperators

structure Plane01Certificate where
  width : ℕ
  layout : Plane01Layout width
  scale : ℤ
  vector : Fin (2 ^ width) → ℤ
  zero : ∀ u, templateResidual (k := width) vector u = 0

def Plane01Certificate.records (C : Plane01Certificate) : List (ℕ × ℤ) :=
  emitPlane01Records C.layout C.scale C.vector

theorem plane01Certificate_residual_zero (C : Plane01Certificate) (m : Occupation) :
    colorPairedResidual (fun t => recordSum t.val C.records) 0 1 m = 0 :=
  emitPlane01Records_residual_zero C.layout C.scale C.vector C.zero m

#print axioms plane01Certificate_residual_zero

def plane01RecordLists (cs : List Plane01Certificate) : List (List (ℕ × ℤ)) :=
  cs.map Plane01Certificate.records

theorem plane01RecordLists_local_zero (cs : List Plane01Certificate)
    (r : List (ℕ × ℤ)) (hr : r ∈ plane01RecordLists cs) (m : Occupation) :
    colorPairedResidual (fun t => recordSum t.val r) 0 1 m = 0 := by
  obtain ⟨C, _, rfl⟩ := List.mem_map.mp hr
  exact plane01Certificate_residual_zero C m

#print axioms plane01RecordLists_local_zero

theorem plane01RecordLists_residual_zero (cs : List Plane01Certificate) (m : Occupation) :
    colorPairedResidual (fun t => recordSum t.val (plane01RecordLists cs).flatten) 0 1 m = 0 :=
  recordAssembly_residual_zero 0 1 (plane01RecordLists cs)
    (plane01RecordLists_local_zero cs) m

#print axioms plane01RecordLists_residual_zero

def colorBlockSlice (b : Fin 256) (rs : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  rs.filter fun r => decide (r.1 / 65536 = b.val)

theorem colorBlockSlice_sum (b : Fin 256) (rs : List (ℕ × ℤ))
    (m : ℕ) (hb : m / 65536 = b.val) :
    recordSum m (colorBlockSlice b rs) = recordSum m rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r.1 / 65536 = b.val
    · have hf : colorBlockSlice b (r :: rs) = r :: colorBlockSlice b rs :=
        List.filter_cons_of_pos (p := fun t : ℕ × ℤ => decide (t.1 / 65536 = b.val))
          (by simp [h])
      rw [hf]
      change (if m = r.1 then r.2 else 0) + recordSum m (colorBlockSlice b rs) =
        (if m = r.1 then r.2 else 0) + recordSum m rs
      rw [ih]
    · have hf : colorBlockSlice b (r :: rs) = colorBlockSlice b rs :=
        List.filter_cons_of_neg (p := fun t : ℕ × ℤ => decide (t.1 / 65536 = b.val))
          (by simp [h])
      have hn : m ≠ r.1 := fun he => h (he ▸ hb)
      rw [hf, ih]
      change recordSum m rs = (if m = r.1 then r.2 else 0) + recordSum m rs
      rw [ite_eq_right hn, zero_add]

#print axioms colorBlockSlice_sum

def plane01BlockRecords (b : Fin 256) (cs : List Plane01Certificate) : List (ℕ × ℤ) :=
  colorBlockSlice b (plane01RecordLists cs).flatten

theorem plane01BlockRecords_append (b : Fin 256) (cs ds : List Plane01Certificate) :
    plane01BlockRecords b (cs ++ ds) =
      plane01BlockRecords b cs ++ plane01BlockRecords b ds := by
  simp only [plane01BlockRecords, plane01RecordLists, List.map_append,
    List.flatten_append, colorBlockSlice, List.filter_append]

#print axioms plane01BlockRecords_append

/-- Natural keys for the original literal six-character records of one block. -/
def colorSourceBlock (b : Fin 256) : List (ℕ × ℤ) :=
  (blockRecords (seedBlocks[b.val]?.getD "").toList).map
    fun r => (65536 * b.val + r.1, r.2)

private theorem sourceBlock_sum_aux (b : Fin 256) (rs : List (ℕ × ℤ))
    (m : ℕ) (hb : m / 65536 = b.val) (hbound : ∀ r ∈ rs, r.1 < 65536) :
    recordSum m (rs.map fun r => (65536 * b.val + r.1, r.2)) =
      recordSum (m % 65536) rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hr := hbound r (List.mem_cons.mpr (Or.inl rfl))
    have ht : ∀ s ∈ rs, s.1 < 65536 := fun s hs =>
      hbound s (List.mem_cons.mpr (Or.inr hs))
    change (if m = 65536 * b.val + r.1 then r.2 else 0) +
      recordSum m (rs.map fun r => (65536 * b.val + r.1, r.2)) =
        (if m % 65536 = r.1 then r.2 else 0) + recordSum (m % 65536) rs
    rw [ih ht]
    by_cases he : m % 65536 = r.1
    · have hv : m = 65536 * b.val + r.1 := by omega
      rw [ite_eq_left he, ite_eq_left hv]
    · have hv : m ≠ 65536 * b.val + r.1 := by omega
      rw [ite_eq_right he, ite_eq_right hv]

theorem colorSourceBlock_sum (b : Fin 256) (m : Occupation)
    (hb : m.val / 65536 = b.val) (hc : blockCheck b.val = true) :
    recordSum m.val (colorSourceBlock b) = seedCoefficient m.val := by
  have hs := blockCheck_sound b.val hc
  unfold colorSourceBlock
  rw [sourceBlock_sum_aux b _ m.val hb hs.2]
  have ho : orderedBlock (m.val / 65536) := by rw [hb]; exact hs.1
  have he := seedCoefficient_eq_recordSeed m ho
  unfold recordSeed at he
  rw [hb] at he
  exact he.symm

#print axioms colorSourceBlock_sum

/-- Radix sorting is only a permutation; equality of sorted lists preserves
multiplicities, including repeated keys or repeated records. -/
theorem plane01Block_sorted_perm (b : Fin 256) (cs : List Plane01Certificate)
    (h : SparseAccumulator.radixRecords 24 (plane01BlockRecords b cs) =
      SparseAccumulator.radixRecords 24 (colorSourceBlock b)) :
    (plane01BlockRecords b cs).Perm (colorSourceBlock b) := by
  have hl := SparseAccumulator.radixRecords_perm 24 (plane01BlockRecords b cs)
  have hr := SparseAccumulator.radixRecords_perm 24 (colorSourceBlock b)
  rw [h] at hl
  exact hl.symm.trans hr

#print axioms plane01Block_sorted_perm

theorem plane01Block_source_coefficient (b : Fin 256) (cs : List Plane01Certificate)
    (m : Occupation) (hb : m.val / 65536 = b.val) (hc : blockCheck b.val = true)
    (hp : (plane01BlockRecords b cs).Perm (colorSourceBlock b)) :
    recordSum m.val (plane01RecordLists cs).flatten = seedCoefficient m.val := by
  calc
    _ = recordSum m.val (plane01BlockRecords b cs) :=
      (colorBlockSlice_sum b _ m.val hb).symm
    _ = recordSum m.val (colorSourceBlock b) := recordSum_perm_color m.val hp
    _ = _ := colorSourceBlock_sum b m hb hc

#print axioms plane01Block_source_coefficient

/-- Once all literal block comparisons hold, the original integer coefficient
function is annihilated at every packed coordinate. -/
theorem packedPlane01_zero_of_block_binding (cs : List Plane01Certificate)
    (hc : ∀ b : Fin 256, blockCheck b.val = true)
    (hp : ∀ b : Fin 256, (plane01BlockRecords b cs).Perm (colorSourceBlock b))
    (m : Occupation) :
    packedColorPlane (0 : Fin 3) (1 : Fin 3)
      (integerPacked (fun t => seedCoefficient t.val)) m = 0 := by
  have he : (fun t : Occupation => seedCoefficient t.val) =
      (fun t : Occupation => recordSum t.val (plane01RecordLists cs).flatten) := by
    funext t
    let b : Fin 256 := ⟨t.val / 65536, by have ht := t.isLt; change t.val < 16777216 at ht; omega⟩
    exact (plane01Block_source_coefficient b cs t rfl (hc b) (hp b)).symm
  rw [packedColorPlane_paired_at _ 0 1 m (by decide), he,
    plane01RecordLists_residual_zero cs m, Int.cast_zero]

#print axioms packedPlane01_zero_of_block_binding

end FCP.BFSSFixed52
