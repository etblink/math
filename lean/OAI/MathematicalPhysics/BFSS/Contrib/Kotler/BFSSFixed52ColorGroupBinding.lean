import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorSourceBinding
import Mathlib.Data.List.Sort

/-! Partitioned source binding. Groups certify their actual records and source
coefficients, independently of any algorithm used to choose the partition. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
open OAI.BFSSQuantum FCP.BFSSMSYPackedColor
open scoped BigOperators

def colorRecordsInBlocks (bs : List (Fin 256)) (rs : List (ℕ × ℤ)) : Bool :=
  rs.all fun r => decide (r.1 / 65536 ∈ bs.map (fun b => b.val))

theorem colorRecordsInBlocks_append (bs : List (Fin 256)) (r s : List (ℕ × ℤ)) :
    colorRecordsInBlocks bs (r ++ s) =
      (colorRecordsInBlocks bs r && colorRecordsInBlocks bs s) := by
  simp only [colorRecordsInBlocks, List.all_append]

#print axioms colorRecordsInBlocks_append

theorem colorBlockSlice_append (b : Fin 256) (r s : List (ℕ × ℤ)) :
    colorBlockSlice b (r ++ s) = colorBlockSlice b r ++ colorBlockSlice b s := by
  simp only [colorBlockSlice, List.filter_append]

#print axioms colorBlockSlice_append

theorem colorMergeSort_perm (r s : List (ℕ × ℤ))
    (h : r.mergeSort (fun x y => decide (x.1 ≤ y.1)) =
      s.mergeSort (fun x y => decide (x.1 ≤ y.1))) : r.Perm s := by
  have hl := List.mergeSort_perm r (fun x y => decide (x.1 ≤ y.1))
  have hr := List.mergeSort_perm s (fun x y => decide (x.1 ≤ y.1))
  rw [h] at hl
  exact hl.symm.trans hr

#print axioms colorMergeSort_perm

theorem recordSum_zero_of_no_key (m : ℕ) (rs : List (ℕ × ℤ))
    (h : ∀ r ∈ rs, m ≠ r.1) : recordSum m rs = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change (if m = r.1 then r.2 else 0) + recordSum m rs = 0
    rw [ite_eq_right (h r (List.mem_cons.mpr (Or.inl rfl))), zero_add]
    exact ih (fun t ht => h t (List.mem_cons.mpr (Or.inr ht)))

#print axioms recordSum_zero_of_no_key

theorem colorSourceBlock_other (b : Fin 256) (m : Occupation)
    (hb : m.val / 65536 ≠ b.val) (hc : blockCheck b.val = true) :
    recordSum m.val (colorSourceBlock b) = 0 := by
  apply recordSum_zero_of_no_key
  intro r hr
  unfold colorSourceBlock at hr
  obtain ⟨t, ht, he⟩ := List.mem_map.mp hr
  have hbound := (blockCheck_sound b.val hc).2 t ht
  intro hm
  have hk : r.1 = 65536 * b.val + t.1 :=
    (congrArg (fun q : ℕ × ℤ => q.1) he).symm
  exact hb (by omega)

#print axioms colorSourceBlock_other

theorem recordSum_flatMap_color {α : Type*} (m : ℕ) (bs : List α)
    (f : α → List (ℕ × ℤ)) :
    recordSum m (bs.flatMap f) = (bs.map fun b => recordSum m (f b)).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change recordSum m (f b ++ bs.flatMap f) =
      recordSum m (f b) + (bs.map fun c => recordSum m (f c)).sum
    rw [recordSum_append_color, ih]

#print axioms recordSum_flatMap_color

theorem colorSourceBlocks_at (bs : List (Fin 256)) (hn : bs.Nodup)
    (hc : ∀ b ∈ bs, blockCheck b.val = true)
    (m : Occupation) (b : Fin 256) (hb : m.val / 65536 = b.val) :
    recordSum m.val (bs.flatMap colorSourceBlock) =
      if b ∈ bs then seedCoefficient m.val else 0 := by
  induction bs with
  | nil => simp [recordSum]
  | cons c cs ih =>
    have hnc := List.nodup_cons.mp hn
    have hcc := hc c (List.mem_cons.mpr (Or.inl rfl))
    have hct : ∀ d ∈ cs, blockCheck d.val = true :=
      fun d hd => hc d (List.mem_cons.mpr (Or.inr hd))
    change recordSum m.val (colorSourceBlock c ++ cs.flatMap colorSourceBlock) = _
    rw [recordSum_append_color, ih hnc.2 hct]
    by_cases he : b = c
    · subst c
      rw [colorSourceBlock_sum b m hb hcc, ite_eq_right hnc.1, add_zero,
        ite_eq_left (List.mem_cons.mpr (Or.inl rfl))]
    · have hv : m.val / 65536 ≠ c.val := fun h => he (Fin.ext (hb.symm.trans h))
      rw [colorSourceBlock_other c m hv hcc, zero_add]
      by_cases hm : b ∈ cs
      · rw [ite_eq_left hm, ite_eq_left (List.mem_cons.mpr (Or.inr hm))]
      · have hnot : b ∉ c :: cs := fun h => (List.mem_cons.mp h).elim he hm
        rw [ite_eq_right hm, ite_eq_right hnot]

#print axioms colorSourceBlocks_at

theorem colorGroup_source_eq (bs : List (Fin 256)) (rs : List (ℕ × ℤ))
    (hn : bs.Nodup) (hc : ∀ b ∈ bs, blockCheck b.val = true)
    (hcover : colorRecordsInBlocks bs rs = true)
    (hbind : ∀ b ∈ bs, (colorBlockSlice b rs).Perm (colorSourceBlock b))
    (m : Occupation) :
    recordSum m.val rs = recordSum m.val (bs.flatMap colorSourceBlock) := by
  let b : Fin 256 := ⟨m.val / 65536, by
    have hm := m.isLt
    change m.val < 16777216 at hm
    omega⟩
  have hb : m.val / 65536 = b.val := rfl
  rw [colorSourceBlocks_at bs hn hc m b hb]
  by_cases hm : b ∈ bs
  · rw [ite_eq_left hm, ← colorBlockSlice_sum b rs m.val hb,
      recordSum_perm_color m.val (hbind b hm), colorSourceBlock_sum b m hb (hc b hm)]
  · rw [ite_eq_right hm]
    apply recordSum_zero_of_no_key
    intro r hr he
    have hk : r.1 / 65536 ∈ bs.map (fun c => c.val) :=
      of_decide_eq_true ((List.all_eq_true.mp hcover) r hr)
    obtain ⟨c, hcm, hcv⟩ := List.mem_map.mp hk
    have hbc : b = c := Fin.ext (hb.symm.trans ((congrArg (fun x : ℕ => x / 65536) he).trans hcv.symm))
    exact hm (hbc.symm ▸ hcm)

#print axioms colorGroup_source_eq

theorem plane01_records_append_zero {r s : List (ℕ × ℤ)}
    (hr : ∀ m : Occupation, colorPairedResidual (fun t => recordSum t.val r) 0 1 m = 0)
    (hs : ∀ m : Occupation, colorPairedResidual (fun t => recordSum t.val s) 0 1 m = 0)
    (m : Occupation) :
    colorPairedResidual (fun t => recordSum t.val (r ++ s)) 0 1 m = 0 := by
  have he : (fun t : Occupation => recordSum t.val (r ++ s)) =
      (fun t : Occupation => recordSum t.val r + recordSum t.val s) :=
    funext (fun t => recordSum_append_color t.val r s)
  rw [he, colorPairedResidual_add, hr m, hs m, add_zero]

#print axioms plane01_records_append_zero

structure Plane01SourceGroup where
  blocks : List (Fin 256)
  records : List (ℕ × ℤ)
  zero : ∀ m : Occupation,
    colorPairedResidual (fun t => recordSum t.val records) 0 1 m = 0
  source : ∀ m : Occupation,
    recordSum m.val records = recordSum m.val (blocks.flatMap colorSourceBlock)

theorem plane01Groups_source (gs : List Plane01SourceGroup) (m : Occupation) :
    recordSum m.val (gs.map Plane01SourceGroup.records).flatten =
      recordSum m.val ((gs.flatMap Plane01SourceGroup.blocks).flatMap colorSourceBlock) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change recordSum m.val (g.records ++ (gs.map Plane01SourceGroup.records).flatten) =
      recordSum m.val ((g.blocks ++ gs.flatMap Plane01SourceGroup.blocks).flatMap colorSourceBlock)
    rw [recordSum_append_color, g.source m, ih, List.flatMap_append, recordSum_append_color]

#print axioms plane01Groups_source

theorem colorSourceAll_sum (m : Occupation) (hc : ∀ b : Fin 256, blockCheck b.val = true) :
    recordSum m.val ((List.finRange 256).flatMap colorSourceBlock) = seedCoefficient m.val := by
  let b : Fin 256 := ⟨m.val / 65536, by
    have hm := m.isLt
    change m.val < 16777216 at hm
    omega⟩
  rw [recordSum_flatMap_color, ← Fin.sum_univ_def]
  rw [Finset.sum_eq_single b]
  · exact colorSourceBlock_sum b m rfl (hc b)
  · intro c _ h
    exact colorSourceBlock_other c m (fun he => h (Fin.ext he.symm)) (hc c)
  · intro h
    exact (h (Finset.mem_univ b)).elim

#print axioms colorSourceAll_sum

/-- Only the source block labels need a global permutation certificate. -/
theorem packedPlane01_zero_of_groups (gs : List Plane01SourceGroup)
    (hc : ∀ b : Fin 256, blockCheck b.val = true)
    (hp : (gs.flatMap Plane01SourceGroup.blocks).Perm (List.finRange 256))
    (m : Occupation) :
    packedColorPlane (0 : Fin 3) (1 : Fin 3)
      (integerPacked (fun t => seedCoefficient t.val)) m = 0 := by
  let rs := gs.map Plane01SourceGroup.records
  apply packedColorPlane_recordAssembly_zero (fun t => seedCoefficient t.val)
    0 1 (by decide) rs rs.flatten
  · intro r hr t
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hr
    exact g.zero t
  · exact List.Perm.refl _
  · intro t
    symm
    calc
      recordSum t.val rs.flatten =
          recordSum t.val ((gs.flatMap Plane01SourceGroup.blocks).flatMap colorSourceBlock) :=
        plane01Groups_source gs t
      _ = recordSum t.val ((List.finRange 256).flatMap colorSourceBlock) :=
        recordSum_perm_color t.val (hp.flatMap_right colorSourceBlock)
      _ = seedCoefficient t.val := colorSourceAll_sum t hc

#print axioms packedPlane01_zero_of_groups

end FCP.BFSSFixed52
