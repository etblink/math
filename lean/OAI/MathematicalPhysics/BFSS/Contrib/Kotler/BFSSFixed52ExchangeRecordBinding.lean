import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorSignedExchange
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorGroupBinding

/-! Sparse signed exchange on the actual source records.
No full occupation enumeration. Local certificates include the zero support. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
noncomputable section
open OAI.BFSSQuantum
open scoped BigOperators

def exchangeMaskExec (m : Occupation) : Occupation :=
  encodeColorBitsExec 24 (fun t => m.val.testBit (exchangeMode t).val)

theorem exchangeMaskExec_eq (m : Occupation) : exchangeMaskExec m = exchangeMask m :=
  encodeColorBitsExec_eq 24 _

#print axioms exchangeMaskExec_eq

def exchangeSignExec (m : Occupation) : ℤ :=
  ((List.finRange 8).map (exchangeFactor m)).prod

theorem exchangeSignExec_eq (m : Occupation) : exchangeSignExec m = exchangeSign m := by
  exact (Fin.prod_univ_def (exchangeFactor m)).symm

#print axioms exchangeSignExec_eq

def exchangeRecordKey (r : ℕ × ℤ) : Occupation :=
  ⟨r.1 % (2 ^ 24), Nat.mod_lt _ (by decide)⟩

def exchangeRecord (r : ℕ × ℤ) : ℕ × ℤ :=
  ((exchangeMaskExec (exchangeRecordKey r)).val, exchangeSignExec (exchangeRecordKey r) * r.2)

theorem exchangeRecord_sum (rs : List (ℕ × ℤ))
    (hb : ∀ r ∈ rs, r.1 < 2 ^ 24) (m : Occupation) :
    recordSum (exchangeMask m).val (rs.map exchangeRecord) =
      exchangeSign m * recordSum m.val rs := by
  induction rs with
  | nil => simp [recordSum]
  | cons r rs ih =>
    have hr := hb r (List.mem_cons.mpr (Or.inl rfl))
    have ht : ∀ s ∈ rs, s.1 < 2 ^ 24 := fun s hs =>
      hb s (List.mem_cons.mpr (Or.inr hs))
    let k := exchangeRecordKey r
    have hk : k.val = r.1 := Nat.mod_eq_of_lt hr
    have hi : (exchangeMask m).val = (exchangeMask k).val ↔ m.val = r.1 := by
      constructor
      · intro h
        have h' := congrArg exchangeMask (Fin.ext h : exchangeMask m = exchangeMask k)
        rw [exchangeMask_involution, exchangeMask_involution] at h'
        exact (congrArg Fin.val h').trans hk
      · intro h
        have h' : m = k := Fin.ext (h.trans hk.symm)
        exact congrArg (fun t : Occupation => (exchangeMask t).val) h'
    change (if (exchangeMask m).val = (exchangeMaskExec k).val then
        exchangeSignExec k * r.2 else 0) +
      recordSum (exchangeMask m).val (rs.map exchangeRecord) =
      exchangeSign m * ((if m.val = r.1 then r.2 else 0) + recordSum m.val rs)
    rw [exchangeMaskExec_eq, exchangeSignExec_eq, ih ht]
    by_cases h : m.val = r.1
    · have hm : m = k := Fin.ext (h.trans hk.symm)
      rw [ite_eq_left (hi.mpr h), ite_eq_left h, ← hm, mul_add]
    · simp only [ite_eq_right (fun e => h (hi.mp e)), ite_eq_right h, zero_add]

#print axioms exchangeRecord_sum

def exchangeGroupRecords (bs : List (Fin 256)) : List (ℕ × ℤ) :=
  bs.flatMap colorSourceBlock

/-- The Boolean certifies both bounded keys and signed multiset equality.
Sorting is used only to establish an exact permutation of the records. -/
def exchangeGroupCheck (bs : List (Fin 256)) : Bool :=
  let rs := exchangeGroupRecords bs
  (rs.all fun r => decide (r.1 < 2 ^ 24)) &&
    decide ((rs.map exchangeRecord).mergeSort (fun x y => decide (x.1 ≤ y.1)) =
      rs.mergeSort (fun x y => decide (x.1 ≤ y.1)))

theorem exchangeGroupCheck_sound (bs : List (Fin 256))
    (h : exchangeGroupCheck bs = true) (m : Occupation) :
    recordSum (exchangeMask m).val (exchangeGroupRecords bs) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords bs) := by
  let rs := exchangeGroupRecords bs
  change ((rs.all fun r => decide (r.1 < 2 ^ 24)) &&
    decide ((rs.map exchangeRecord).mergeSort (fun x y => decide (x.1 ≤ y.1)) =
      rs.mergeSort (fun x y => decide (x.1 ≤ y.1)))) = true at h
  have hh := Bool.and_eq_true_iff.mp h
  have hb : ∀ r ∈ rs, r.1 < 2 ^ 24 :=
    fun r hr => of_decide_eq_true ((List.all_eq_true.mp hh.1) r hr)
  have hp : (rs.map exchangeRecord).Perm rs :=
    colorMergeSort_perm _ _ (of_decide_eq_true hh.2)
  calc
    _ = recordSum (exchangeMask m).val (rs.map exchangeRecord) :=
      (recordSum_perm_color _ hp).symm
    _ = _ := exchangeRecord_sum rs hb m

#print axioms exchangeGroupCheck_sound

theorem exchangeGroups_recordSum (gs : List (List (Fin 256)))
    (h : ∀ bs ∈ gs, exchangeGroupCheck bs = true) (m : Occupation) :
    recordSum (exchangeMask m).val (gs.flatMap exchangeGroupRecords) =
      exchangeSign m * recordSum m.val (gs.flatMap exchangeGroupRecords) := by
  induction gs with
  | nil => simp [recordSum]
  | cons bs gs ih =>
    have hb := h bs (List.mem_cons.mpr (Or.inl rfl))
    have ht : ∀ cs ∈ gs, exchangeGroupCheck cs = true :=
      fun cs hc => h cs (List.mem_cons.mpr (Or.inr hc))
    change recordSum (exchangeMask m).val (exchangeGroupRecords bs ++ gs.flatMap exchangeGroupRecords) =
      exchangeSign m * recordSum m.val (exchangeGroupRecords bs ++ gs.flatMap exchangeGroupRecords)
    rw [recordSum_append_color, recordSum_append_color, exchangeGroupCheck_sound bs hb m,
      ih ht, mul_add]

#print axioms exchangeGroups_recordSum

theorem exchangeGroups_flatMap (gs : List (List (Fin 256))) :
    gs.flatMap exchangeGroupRecords = gs.flatten.flatMap colorSourceBlock := by
  induction gs with
  | nil => rfl
  | cons bs gs ih =>
    change bs.flatMap colorSourceBlock ++ gs.flatMap exchangeGroupRecords =
      (bs ++ gs.flatten).flatMap colorSourceBlock
    rw [List.flatMap_append, ← ih]

#print axioms exchangeGroups_flatMap

theorem frozen_exchange_of_groups (gs : List (List (Fin 256)))
    (hc : ∀ b : Fin 256, blockCheck b.val = true)
    (hp : gs.flatten.Perm (List.finRange 256))
    (hs : ∀ bs ∈ gs, exchangeGroupCheck bs = true) (m : Occupation) :
    seedCoefficient (exchangeMask m).val = exchangeSign m * seedCoefficient m.val := by
  have hsource (t : Occupation) :
      recordSum t.val (gs.flatMap exchangeGroupRecords) = seedCoefficient t.val := by
    rw [exchangeGroups_flatMap,
      recordSum_perm_color t.val (hp.flatMap_right colorSourceBlock)]
    exact colorSourceAll_sum t hc
  simpa only [hsource] using exchangeGroups_recordSum gs hs m

#print axioms frozen_exchange_of_groups

end
end FCP.BFSSFixed52
