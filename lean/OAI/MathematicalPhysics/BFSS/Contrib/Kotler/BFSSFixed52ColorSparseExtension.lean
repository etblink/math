import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorCanonicalSector
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52SeedRecords
import Mathlib.Algebra.BigOperators.Fin

/-! Exact sparse assembly. No premise about the support or coefficients of the
frozen seed is discharged here. Sector images need not be disjoint. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
open OAI.BFSSQuantum FCP.BFSSMSYPackedMask FCP.BFSSMSYPackedColor
open scoped BigOperators

theorem colorPredecessor_involutive (p q : Fin 24) :
    Function.Involutive (fun m => colorPairPredecessor m p q) := by
  intro m
  apply colorMask_ext
  intro t
  simp only [colorPairPredecessor, xorMask_bit]
  cases m.val.testBit t.val <;> cases decide (p.val = t.val) <;>
    cases decide (q.val = t.val) <;> rfl

#print axioms colorPredecessor_involutive

theorem colorPredecessor_active (m : Occupation) (p q : Fin 24) (h : p ≠ q) :
    ((colorPairPredecessor m p q).val.testBit p.val ≠
      (colorPairPredecessor m p q).val.testBit q.val) ↔
        m.val.testBit p.val ≠ m.val.testBit q.val := by
  have hpq : p.val ≠ q.val := fun he => h (Fin.ext he)
  have hp : (colorPairPredecessor m p q).val.testBit p.val =
      Bool.not (m.val.testBit p.val) := by
    simp [colorPairPredecessor, xorMask_bit, Ne.symm hpq]
  have hq : (colorPairPredecessor m p q).val.testBit q.val =
      Bool.not (m.val.testBit q.val) := by
    simp [colorPairPredecessor, xorMask_bit, hpq]
  rw [hp, hq]
  cases m.val.testBit p.val <;> cases m.val.testBit q.val <;> decide

#print axioms colorPredecessor_active

private theorem mode_distinct (j : Fin 8) (a b : Fin 3) (h : a ≠ b) :
    colorModeAt j a ≠ colorModeAt j b := by
  intro he
  apply h
  apply Fin.ext
  have hv := congrArg (fun t : Fin 24 => t.val) he
  change 3 * j.val + a.val = 3 * j.val + b.val at hv
  omega

/-- The image of a lawful sector is closed under any active predecessor,
in both directions. This is the off-image zero-extension argument. -/
theorem sector_predecessor_outside {k : ℕ} {a b : Fin 3}
    (S : ColorSector k a b) (hab : a ≠ b) (m : Occupation)
    (hm : ∀ u, m ≠ S.embedMask u) (j : Fin 8)
    (ha : m.val.testBit (colorModeAt j a).val ≠
      m.val.testBit (colorModeAt j b).val) :
    ∀ u, colorPairPredecessor m (colorModeAt j a) (colorModeAt j b) ≠ S.embedMask u := by
  intro u hu
  let p := colorModeAt j a
  let q := colorModeAt j b
  have hactive : (colorPairPredecessor m p q).val.testBit p.val ≠
      (colorPairPredecessor m p q).val.testBit q.val :=
    (colorPredecessor_active m p q (mode_distinct j a b hab)).mpr ha
  change colorPairPredecessor m p q = S.embedMask u at hu
  rw [hu] at hactive
  have hj : j ∈ (Finset.univ : Finset (Fin k)).map S.site := (S.active u j).mp hactive
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hj
  have he : m = S.embedMask (xorMask (n := k) u i) := by
    calc
      _ = colorPairPredecessor (colorPairPredecessor m p q) p q :=
        (colorPredecessor_involutive p q m).symm
      _ = colorPairPredecessor (S.embedMask u) p q :=
        congrArg (fun t => colorPairPredecessor t p q) hu
      _ = _ := by
        simpa only [p, q, hi] using S.predecessor u i
  exact hm _ he

#print axioms sector_predecessor_outside

/-- One signed/scaled contribution per local coordinate, with explicit zeros. -/
def sectorDenseRecords {k : ℕ} {a b : Fin 3}
    (S : ColorSector k a b) (c : ℤ) (v : Fin (2 ^ k) → ℤ) : List (ℕ × ℤ) :=
  List.ofFn fun u => ((S.embedMask u).val, sectorTwist S.spectator u * (c * v u))

def sectorSparseRecords {k : ℕ} {a b : Fin 3}
    (S : ColorSector k a b) (c : ℤ) (v : Fin (2 ^ k) → ℤ) : List (ℕ × ℤ) :=
  (sectorDenseRecords S c v).filter fun r => decide (r.2 ≠ 0)

private theorem recordSum_cons_color (m : ℕ) (r : ℕ × ℤ) (rs : List (ℕ × ℤ)) :
    recordSum m (r :: rs) = (if m = r.1 then r.2 else 0) + recordSum m rs := rfl

theorem recordSum_filter_nonzero_color (m : ℕ) (rs : List (ℕ × ℤ)) :
    recordSum m (rs.filter fun r => decide (r.2 ≠ 0)) = recordSum m rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r.2 = 0
    · have hf : (r :: rs).filter (fun t => decide (t.2 ≠ 0)) =
          rs.filter (fun t => decide (t.2 ≠ 0)) :=
        List.filter_cons_of_neg (p := fun t : ℕ × ℤ => decide (t.2 ≠ 0)) (by simp [h])
      rw [hf, ih]
      symm
      simp only [recordSum_cons_color, h, ite_self, zero_add]
    · have hf : (r :: rs).filter (fun t => decide (t.2 ≠ 0)) =
          r :: rs.filter (fun t => decide (t.2 ≠ 0)) :=
        List.filter_cons_of_pos (p := fun t : ℕ × ℤ => decide (t.2 ≠ 0)) (by simp [h])
      simp only [hf, recordSum_cons_color, ih]

#print axioms recordSum_filter_nonzero_color

def sectorExtension {k : ℕ} {a b : Fin 3}
    (S : ColorSector k a b) (c : ℤ) (v : Fin (2 ^ k) → ℤ) (m : Occupation) : ℤ :=
  recordSum m.val (sectorSparseRecords S c v)

theorem sectorExtension_sum {k : ℕ} {a b : Fin 3}
    (S : ColorSector k a b) (c : ℤ) (v : Fin (2 ^ k) → ℤ) (m : Occupation) :
    sectorExtension S c v m = ∑ u : Fin (2 ^ k),
      if m = S.embedMask u then sectorTwist S.spectator u * (c * v u) else 0 := by
  unfold sectorExtension sectorSparseRecords
  rw [recordSum_filter_nonzero_color]
  unfold recordSum sectorDenseRecords
  rw [List.map_ofFn, Fin.sum_ofFn]
  apply Finset.sum_congr rfl
  intro u _
  change (if m.val = (S.embedMask u).val then _ else _) = _
  by_cases h : m = S.embedMask u
  · have hv : m.val = (S.embedMask u).val :=
      congrArg (fun t : Occupation => t.val) h
    rw [ite_eq_left hv, ite_eq_left h]
  · have hv : m.val ≠ (S.embedMask u).val := fun he => h (Fin.ext he)
    rw [ite_eq_right hv, ite_eq_right h]

#print axioms sectorExtension_sum

theorem sectorExtension_on {k : ℕ} {a b : Fin 3}
    (S : ColorSector k a b) (hinj : Function.Injective S.embedMask)
    (c : ℤ) (v : Fin (2 ^ k) → ℤ) (u : Fin (2 ^ k)) :
    sectorExtension S c v (S.embedMask u) = sectorTwist S.spectator u * (c * v u) := by
  rw [sectorExtension_sum]
  calc
    _ = (if S.embedMask u = S.embedMask u then
        sectorTwist S.spectator u * (c * v u) else 0) := by
      apply Fintype.sum_eq_single u
      intro j hj
      exact ite_eq_right (fun he => hj (hinj he.symm))
    _ = _ := ite_eq_left rfl

#print axioms sectorExtension_on

theorem sectorExtension_off {k : ℕ} {a b : Fin 3}
    (S : ColorSector k a b) (c : ℤ) (v : Fin (2 ^ k) → ℤ)
    (m : Occupation) (hm : ∀ u, m ≠ S.embedMask u) :
    sectorExtension S c v m = 0 := by
  rw [sectorExtension_sum]
  exact Finset.sum_eq_zero (fun u _ => ite_eq_right (hm u))

#print axioms sectorExtension_off

theorem sectorExtension_residual_zero {k : ℕ} {a b : Fin 3}
    (S : ColorSector k a b) (hab : a ≠ b) (hinj : Function.Injective S.embedMask)
    (c : ℤ) (v : Fin (2 ^ k) → ℤ)
    (hz : ∀ u, templateResidual (k := k) v u = 0) (m : Occupation) :
    colorPairedResidual (sectorExtension S c v) a b m = 0 := by
  classical
  by_cases h : ∃ u, m = S.embedMask u
  · obtain ⟨u, rfl⟩ := h
    have hbind : sectorVector S (sectorExtension S c v) = (fun j => c * v j) := by
      funext j
      unfold sectorVector
      rw [sectorExtension_on S hinj c v j, ← mul_assoc, sectorTwist_square, one_mul]
    rw [colorPairedResidual_sector, hbind, templateResidual_scale (k := k), hz u,
      mul_zero, mul_zero]
  · unfold colorPairedResidual
    apply Finset.sum_eq_zero
    intro j _
    by_cases he : m.val.testBit (colorModeAt j a).val =
        m.val.testBit (colorModeAt j b).val
    · exact ite_eq_left he
    · rw [ite_eq_right he]
      rw [sectorExtension_off S c v _
        (sector_predecessor_outside S hab m (fun u hu => h ⟨u, hu⟩) j he), mul_zero]

#print axioms sectorExtension_residual_zero

theorem colorPairedResidual_add (f g : Occupation → ℤ) (a b : Fin 3) (m : Occupation) :
    colorPairedResidual (fun t => f t + g t) a b m =
      colorPairedResidual f a b m + colorPairedResidual g a b m := by
  unfold colorPairedResidual
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : m.val.testBit (colorModeAt j a).val =
      m.val.testBit (colorModeAt j b).val
  · simp [h]
  · simp [h, mul_add]

#print axioms colorPairedResidual_add

theorem colorPairedResidual_zero (a b : Fin 3) (m : Occupation) :
    colorPairedResidual (fun _ => 0) a b m = 0 := by
  simp [colorPairedResidual]

#print axioms colorPairedResidual_zero

theorem recordSum_append_color (m : ℕ) (r s : List (ℕ × ℤ)) :
    recordSum m (r ++ s) = recordSum m r + recordSum m s := by
  simp [recordSum]

#print axioms recordSum_append_color

theorem recordSum_perm_color (m : ℕ) {r s : List (ℕ × ℤ)} (h : r.Perm s) :
    recordSum m r = recordSum m s := by
  exact (h.map (fun x => if m = x.1 then x.2 else 0)).sum_eq

#print axioms recordSum_perm_color

/-- Every emitted list is locally certified; flattening and arbitrary record
reordering preserve global zero residuals, even with overlapping images. -/
theorem recordAssembly_residual_zero (a b : Fin 3) (rs : List (List (ℕ × ℤ)))
    (h : ∀ r ∈ rs, ∀ m : Occupation,
      colorPairedResidual (fun t => recordSum t.val r) a b m = 0)
    (m : Occupation) :
    colorPairedResidual (fun t => recordSum t.val rs.flatten) a b m = 0 := by
  induction rs with
  | nil => exact colorPairedResidual_zero a b m
  | cons r rs ih =>
    have he : (fun t : Occupation => recordSum t.val (r :: rs).flatten) =
        (fun t : Occupation => recordSum t.val r + recordSum t.val rs.flatten) := by
      funext t
      exact recordSum_append_color t.val r rs.flatten
    rw [he, colorPairedResidual_add, h r (List.mem_cons.mpr (Or.inl rfl)) m,
      ih (fun s hs => h s (List.mem_cons.mpr (Or.inr hs))), zero_add]

#print axioms recordAssembly_residual_zero

theorem packedColorPlane_recordAssembly_zero (f : Occupation → ℤ) (a b : Fin 3)
    (hab : a.val < b.val) (rs : List (List (ℕ × ℤ))) (source : List (ℕ × ℤ))
    (hlocal : ∀ r ∈ rs, ∀ m : Occupation,
      colorPairedResidual (fun t => recordSum t.val r) a b m = 0)
    (hperm : rs.flatten.Perm source)
    (hbind : ∀ m : Occupation, f m = recordSum m.val source)
    (m : Occupation) :
    packedColorPlane a b (integerPacked f) m = 0 := by
  have he : f = (fun t => recordSum t.val rs.flatten) :=
    funext (fun t => (hbind t).trans (recordSum_perm_color t.val hperm).symm)
  rw [packedColorPlane_paired_at f a b m hab, he,
    recordAssembly_residual_zero a b rs hlocal m, Int.cast_zero]

#print axioms packedColorPlane_recordAssembly_zero

end FCP.BFSSFixed52
