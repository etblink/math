import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorSectorTransport
import Mathlib.Data.Finset.Sort

/-! Canonical ascending occupation sectors. All bit laws are independent of
the fixed seed; numeric binding to a generated catalog is a separate gate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
noncomputable section
open OAI.BFSSQuantum FCP.BFSSMSYPackedMask FCP.BFSSMSYPackedColor
open scoped BigOperators

/-- Reuse the qualified finite-width decoder equivalence in the reverse direction. -/
def encodeColorBits (n : ℕ) (f : Fin n → Bool) : Fin (2 ^ n) :=
  (maskEquiv n).symm (Finset.univ.filter fun i => f i = true)

theorem encodeColorBits_bit (n : ℕ) (f : Fin n → Bool) (i : Fin n) :
    (encodeColorBits n f).val.testBit i.val = f i := by
  have h : decodeMask (encodeColorBits n f) =
      Finset.univ.filter (fun j => f j = true) :=
    (maskEquiv n).apply_symm_apply _
  cases hb : f i with
  | false =>
    cases hm : (encodeColorBits n f).val.testBit i.val with
    | false => rfl
    | true =>
      have hi : i ∈ decodeMask (encodeColorBits n f) := (mem_decodeMask _ _).mpr hm
      rw [h, Finset.mem_filter] at hi
      simp [hb] at hi
  | true =>
    exact (mem_decodeMask _ _).mp (by
      rw [h, Finset.mem_filter]
      exact ⟨Finset.mem_univ i, hb⟩)

#print axioms encodeColorBits_bit

theorem colorMask_ext {n : ℕ} (x y : Fin (2 ^ n))
    (h : ∀ i : Fin n, x.val.testBit i.val = y.val.testBit i.val) : x = y := by
  apply decodeMask_injective n
  ext i
  rw [mem_decodeMask, mem_decodeMask, h i]

#print axioms colorMask_ext

def colorModeSite (t : Fin 24) : Fin 8 :=
  ⟨t.val / 3, by have ht := t.isLt; omega⟩

def colorModeColor (t : Fin 24) : Fin 3 :=
  ⟨t.val % 3, Nat.mod_lt _ (by decide)⟩

private theorem modeSite_at (j : Fin 8) (c : Fin 3) :
    colorModeSite (colorModeAt j c) = j := by
  apply Fin.ext
  change (3 * j.val + c.val) / 3 = j.val
  have hc := c.isLt
  omega

private theorem modeColor_at (j : Fin 8) (c : Fin 3) :
    colorModeColor (colorModeAt j c) = c := by
  apply Fin.ext
  change (3 * j.val + c.val) % 3 = c.val
  have hc := c.isLt
  omega

theorem colorMode_decompose (t : Fin 24) :
    colorModeAt (colorModeSite t) (colorModeColor t) = t := by
  apply Fin.ext
  change 3 * (t.val / 3) + t.val % 3 = t.val
  omega

#print axioms colorMode_decompose

private theorem modeAt_val_eq (j l : Fin 8) (c d : Fin 3) :
    (colorModeAt j c).val = (colorModeAt l d).val ↔ j = l ∧ c = d := by
  constructor
  · intro h
    have he : colorModeAt j c = colorModeAt l d := Fin.ext h
    exact ⟨(modeSite_at j c).symm.trans ((congrArg colorModeSite he).trans (modeSite_at l d)),
      (modeColor_at j c).symm.trans ((congrArg colorModeColor he).trans (modeColor_at l d))⟩
  · rintro ⟨rfl, rfl⟩
    rfl

def colorActiveSites (a b : Fin 3) (m : Occupation) : Finset (Fin 8) :=
  Finset.univ.filter fun j =>
    m.val.testBit (colorModeAt j a).val ≠ m.val.testBit (colorModeAt j b).val

theorem mem_colorActiveSites (a b : Fin 3) (m : Occupation) (j : Fin 8) :
    j ∈ colorActiveSites a b m ↔
      m.val.testBit (colorModeAt j a).val ≠ m.val.testBit (colorModeAt j b).val := by
  simp [colorActiveSites]

#print axioms mem_colorActiveSites

def canonicalSite (a b : Fin 3) (m : Occupation) :
    Fin (colorActiveSites a b m).card ↪ Fin 8 :=
  ((colorActiveSites a b m).orderEmbOfFin rfl).toEmbedding

def canonicalIndex (a b : Fin 3) (m : Occupation) (j : Fin 8)
    (h : j ∈ colorActiveSites a b m) : Fin (colorActiveSites a b m).card :=
  ((colorActiveSites a b m).orderIsoOfFin rfl).symm ⟨j, h⟩

theorem canonicalSite_mem (a b : Fin 3) (m : Occupation)
    (i : Fin (colorActiveSites a b m).card) :
    canonicalSite a b m i ∈ colorActiveSites a b m :=
  Finset.orderEmbOfFin_mem _ rfl i

#print axioms canonicalSite_mem

theorem canonicalSite_image (a b : Fin 3) (m : Occupation) :
    (Finset.univ : Finset (Fin (colorActiveSites a b m).card)).map
      (canonicalSite a b m) = colorActiveSites a b m :=
  Finset.map_orderEmbOfFin_univ _ rfl

#print axioms canonicalSite_image

theorem canonicalSite_strictMono (a b : Fin 3) (m : Occupation) :
    StrictMono (canonicalSite a b m) :=
  ((colorActiveSites a b m).orderEmbOfFin rfl).strictMono

#print axioms canonicalSite_strictMono

theorem canonicalSite_index (a b : Fin 3) (m : Occupation) (j : Fin 8)
    (h : j ∈ colorActiveSites a b m) :
    canonicalSite a b m (canonicalIndex a b m j h) = j := by
  exact congrArg (fun x : ↥(colorActiveSites a b m) => x.val)
    (((colorActiveSites a b m).orderIsoOfFin rfl).apply_symm_apply ⟨j, h⟩)

#print axioms canonicalSite_index

theorem canonicalIndex_site (a b : Fin 3) (m : Occupation)
    (i : Fin (colorActiveSites a b m).card)
    (h : canonicalSite a b m i ∈ colorActiveSites a b m) :
    canonicalIndex a b m (canonicalSite a b m i) h = i := by
  change ((colorActiveSites a b m).orderIsoOfFin rfl).symm ⟨canonicalSite a b m i, h⟩ = i
  have he : (⟨canonicalSite a b m i, h⟩ : ↥(colorActiveSites a b m)) =
      ((colorActiveSites a b m).orderIsoOfFin rfl) i := Subtype.ext rfl
  exact (congrArg ((colorActiveSites a b m).orderIsoOfFin rfl).symm he).trans
    (((colorActiveSites a b m).orderIsoOfFin rfl).symm_apply_apply i)

#print axioms canonicalIndex_site

def canonicalSectorBit (a b : Fin 3) (m : Occupation)
    (u : Fin (2 ^ (colorActiveSites a b m).card)) (j : Fin 8) (c : Fin 3) : Bool :=
  if h : j ∈ colorActiveSites a b m then
    let z := u.val.testBit (canonicalIndex a b m j h).val
    if c = a then !z else if c = b then z else m.val.testBit (colorModeAt j c).val
  else m.val.testBit (colorModeAt j c).val

def canonicalSectorMask (a b : Fin 3) (m : Occupation)
    (u : Fin (2 ^ (colorActiveSites a b m).card)) : Occupation :=
  encodeColorBits 24 (fun t => canonicalSectorBit a b m u (colorModeSite t) (colorModeColor t))

theorem canonicalSectorMask_bit (a b : Fin 3) (m : Occupation)
    (u : Fin (2 ^ (colorActiveSites a b m).card)) (j : Fin 8) (c : Fin 3) :
    (canonicalSectorMask a b m u).val.testBit (colorModeAt j c).val =
      canonicalSectorBit a b m u j c := by
  unfold canonicalSectorMask
  rw [encodeColorBits_bit, modeSite_at, modeColor_at]

#print axioms canonicalSectorMask_bit

private theorem canonicalBit_a (a b : Fin 3) (m : Occupation)
    (u : Fin (2 ^ (colorActiveSites a b m).card)) (j : Fin 8)
    (h : j ∈ colorActiveSites a b m) :
    (canonicalSectorMask a b m u).val.testBit (colorModeAt j a).val =
      !(u.val.testBit (canonicalIndex a b m j h).val) := by
  rw [canonicalSectorMask_bit, canonicalSectorBit, dite_eq_left h, ite_eq_left rfl]

private theorem canonicalBit_b (a b : Fin 3) (m : Occupation)
    (u : Fin (2 ^ (colorActiveSites a b m).card)) (j : Fin 8)
    (h : j ∈ colorActiveSites a b m) (hne : a ≠ b) :
    (canonicalSectorMask a b m u).val.testBit (colorModeAt j b).val =
      u.val.testBit (canonicalIndex a b m j h).val := by
  rw [canonicalSectorMask_bit, canonicalSectorBit, dite_eq_left h,
    ite_eq_right (Ne.symm hne), ite_eq_left rfl]

private theorem canonicalBit_inactive (a b : Fin 3) (m : Occupation)
    (u : Fin (2 ^ (colorActiveSites a b m).card)) (j : Fin 8) (c : Fin 3)
    (h : j ∉ colorActiveSites a b m) :
    (canonicalSectorMask a b m u).val.testBit (colorModeAt j c).val =
      m.val.testBit (colorModeAt j c).val := by
  rw [canonicalSectorMask_bit, canonicalSectorBit, dite_eq_right h]

theorem canonicalBit_other (a b : Fin 3) (m : Occupation)
    (u : Fin (2 ^ (colorActiveSites a b m).card)) (j : Fin 8) (c : Fin 3)
    (ha : c ≠ a) (hb : c ≠ b) :
    (canonicalSectorMask a b m u).val.testBit (colorModeAt j c).val =
      m.val.testBit (colorModeAt j c).val := by
  by_cases h : j ∈ colorActiveSites a b m
  · rw [canonicalSectorMask_bit, canonicalSectorBit, dite_eq_left h,
      ite_eq_right ha, ite_eq_right hb]
  · exact canonicalBit_inactive a b m u j c h

#print axioms canonicalBit_other

theorem canonicalSector_active (a b : Fin 3) (m : Occupation) (hne : a ≠ b)
    (u : Fin (2 ^ (colorActiveSites a b m).card)) (j : Fin 8) :
    ((canonicalSectorMask a b m u).val.testBit (colorModeAt j a).val ≠
      (canonicalSectorMask a b m u).val.testBit (colorModeAt j b).val) ↔
      j ∈ colorActiveSites a b m := by
  by_cases h : j ∈ colorActiveSites a b m
  · rw [canonicalBit_a a b m u j h, canonicalBit_b a b m u j h hne]
    constructor
    · intro _
      exact h
    · intro _
      cases u.val.testBit (canonicalIndex a b m j h).val <;> decide
  · rw [canonicalBit_inactive a b m u j a h, canonicalBit_inactive a b m u j b h]
    exact (mem_colorActiveSites a b m j).symm

#print axioms canonicalSector_active

theorem canonicalSector_qbit (a b : Fin 3) (m : Occupation) (hne : a ≠ b)
    (u : Fin (2 ^ (colorActiveSites a b m).card))
    (i : Fin (colorActiveSites a b m).card) :
    (canonicalSectorMask a b m u).val.testBit (colorModeAt (canonicalSite a b m i) b).val =
      u.val.testBit i.val := by
  rw [canonicalBit_b a b m u _ (canonicalSite_mem a b m i) hne, canonicalIndex_site]

#print axioms canonicalSector_qbit

private theorem canonicalBit_offsite (a b : Fin 3) (m : Occupation)
    (u : Fin (2 ^ (colorActiveSites a b m).card))
    (i : Fin (colorActiveSites a b m).card) (j : Fin 8) (c : Fin 3)
    (hj : canonicalSite a b m i ≠ j) :
    (canonicalSectorMask a b m (xorMask (n := (colorActiveSites a b m).card) u i)).val.testBit (colorModeAt j c).val =
      (canonicalSectorMask a b m u).val.testBit (colorModeAt j c).val := by
  rw [canonicalSectorMask_bit, canonicalSectorMask_bit]
  by_cases h : j ∈ colorActiveSites a b m
  · have hi : i.val ≠ (canonicalIndex a b m j h).val := by
      intro he
      apply hj
      exact (congrArg (canonicalSite a b m) (Fin.ext he)).trans
        (canonicalSite_index a b m j h)
    have hbit : (xorMask (n := (colorActiveSites a b m).card) u i).val.testBit (canonicalIndex a b m j h).val =
        u.val.testBit (canonicalIndex a b m j h).val := by
      simp [xorMask_bit, hi]
    simp only [canonicalSectorBit, dite_eq_left h, hbit]
  · simp only [canonicalSectorBit, dite_eq_right h]

theorem canonicalSector_predecessor (a b : Fin 3) (m : Occupation) (hne : a ≠ b)
    (u : Fin (2 ^ (colorActiveSites a b m).card))
    (i : Fin (colorActiveSites a b m).card) :
    colorPairPredecessor (canonicalSectorMask a b m u)
      (colorModeAt (canonicalSite a b m i) a) (colorModeAt (canonicalSite a b m i) b) =
        canonicalSectorMask a b m (xorMask (n := (colorActiveSites a b m).card) u i) := by
  apply colorMask_ext
  intro t
  have ht : colorModeAt (colorModeSite t) (colorModeColor t) = t := colorMode_decompose t
  obtain ⟨j, c, rfl⟩ : ∃ (j : Fin 8) (c : Fin 3), colorModeAt j c = t :=
    ⟨colorModeSite t, colorModeColor t, ht⟩
  rw [colorPairPredecessor, xorMask_bit, xorMask_bit]
  simp only [modeAt_val_eq]
  by_cases hj : canonicalSite a b m i = j
  · subst j
    have hm := canonicalSite_mem a b m i
    by_cases ha : c = a
    · subst c
      rw [canonicalBit_a a b m u _ hm, canonicalBit_a a b m (xorMask (n := (colorActiveSites a b m).card) u i) _ hm,
        canonicalIndex_site, xorMask_bit]
      simp [Ne.symm hne]
    · by_cases hb : c = b
      · subst c
        rw [canonicalSector_qbit a b m hne u i, canonicalSector_qbit a b m hne (xorMask (n := (colorActiveSites a b m).card) u i) i,
          xorMask_bit]
        simp [hne]
      · rw [canonicalBit_other a b m u _ c ha hb,
          canonicalBit_other a b m (xorMask (n := (colorActiveSites a b m).card) u i) _ c ha hb]
        simp [Ne.symm ha, Ne.symm hb]
  · rw [canonicalBit_offsite a b m u i j c hj]
    simp [hj]

#print axioms canonicalSector_predecessor

def canonicalSpectator (a b : Fin 3) (m : Occupation)
    (i : Fin (colorActiveSites a b m).card) : Bool :=
  if b.val = a.val + 2 then
    m.val.testBit (colorModeAt (canonicalSite a b m i) (1 : Fin 3)).val
  else false

theorem canonicalSector_spectator (a b : Fin 3) (m : Occupation)
    (u : Fin (2 ^ (colorActiveSites a b m).card))
    (i : Fin (colorActiveSites a b m).card) :
    colorSpectatorSign (canonicalSectorMask a b m u)
      (colorModeAt (canonicalSite a b m i) a) (colorModeAt (canonicalSite a b m i) b) =
        colorBitSign (canonicalSpectator a b m i) := by
  by_cases h : b.val = a.val + 2
  · have ha : a = 0 := by
      apply Fin.ext
      have hb := b.isLt
      change a.val = 0
      omega
    have hb : b = 2 := by
      apply Fin.ext
      have hav : a.val = 0 := congrArg (fun x : Fin 3 => x.val) ha
      change b.val = 2
      omega
    have hc : (1 : Fin 3) ≠ a := by rw [ha]; decide
    have hd : (1 : Fin 3) ≠ b := by rw [hb]; decide
    have hmode : (colorModeAt (canonicalSite a b m i) b).val =
        (colorModeAt (canonicalSite a b m i) a).val + 2 := by
      change 3 * (canonicalSite a b m i).val + b.val =
        3 * (canonicalSite a b m i).val + a.val + 2
      omega
    rw [colorSpectatorSign, ite_eq_left hmode, canonicalSpectator, ite_eq_left h]
    have he : (colorModeAt (canonicalSite a b m i) a).val + 1 =
        (colorModeAt (canonicalSite a b m i) (1 : Fin 3)).val := by
      change 3 * (canonicalSite a b m i).val + a.val + 1 =
        3 * (canonicalSite a b m i).val + 1
      have hav : a.val = 0 := congrArg (fun x : Fin 3 => x.val) ha
      omega
    rw [he, canonicalBit_other a b m u _ 1 hc hd]
  · have hn : (colorModeAt (canonicalSite a b m i) b).val ≠
        (colorModeAt (canonicalSite a b m i) a).val + 2 := by
      change 3 * (canonicalSite a b m i).val + b.val ≠
        3 * (canonicalSite a b m i).val + a.val + 2
      omega
    rw [colorSpectatorSign, ite_eq_right hn, canonicalSpectator, ite_eq_right h]
    rfl

#print axioms canonicalSector_spectator

def canonicalColorSector (a b : Fin 3) (m : Occupation) (hne : a ≠ b) :
    ColorSector (colorActiveSites a b m).card a b where
  site := canonicalSite a b m
  embedMask := canonicalSectorMask a b m
  spectator := canonicalSpectator a b m
  active := by
    intro u j
    rw [canonicalSite_image]
    exact canonicalSector_active a b m hne u j
  qbit := canonicalSector_qbit a b m hne
  predecessor := canonicalSector_predecessor a b m hne
  spectator_eq := canonicalSector_spectator a b m

def canonicalCoordinate (a b : Fin 3) (m : Occupation) :
    Fin (2 ^ (colorActiveSites a b m).card) :=
  encodeColorBits _ (fun i => m.val.testBit (colorModeAt (canonicalSite a b m i) b).val)

private theorem bool_not_eq_of_ne (x y : Bool) (h : x ≠ y) : Bool.not y = x := by
  cases x <;> cases y <;> simp_all

theorem canonicalSector_recover (a b : Fin 3) (m : Occupation) (hne : a ≠ b) :
    canonicalSectorMask a b m (canonicalCoordinate a b m) = m := by
  apply colorMask_ext
  intro t
  obtain ⟨j, c, rfl⟩ : ∃ (j : Fin 8) (c : Fin 3), colorModeAt j c = t :=
    ⟨colorModeSite t, colorModeColor t, colorMode_decompose t⟩
  by_cases h : j ∈ colorActiveSites a b m
  · by_cases ha : c = a
    · subst c
      rw [canonicalBit_a a b m _ j h, canonicalCoordinate, encodeColorBits_bit,
        canonicalSite_index]
      exact bool_not_eq_of_ne _ _ ((mem_colorActiveSites a b m j).mp h)
    · by_cases hb : c = b
      · subst c
        rw [canonicalBit_b a b m _ j h hne, canonicalCoordinate, encodeColorBits_bit,
          canonicalSite_index]
      · exact canonicalBit_other a b m _ j c ha hb
  · exact canonicalBit_inactive a b m _ j c h

#print axioms canonicalSector_recover

theorem canonicalSector_injective (a b : Fin 3) (m : Occupation) (hne : a ≠ b) :
    Function.Injective (canonicalSectorMask a b m) := by
  intro u v h
  apply colorMask_ext
  intro i
  rw [← canonicalSector_qbit a b m hne u i, ← canonicalSector_qbit a b m hne v i, h]

#print axioms canonicalSector_injective

theorem colorSector_universal (a b : Fin 3) (m : Occupation) (hab : a < b) :
    ∃ (k : ℕ) (S : ColorSector k a b) (u : Fin (2 ^ k)),
      S.embedMask u = m ∧ StrictMono S.site :=
  ⟨(colorActiveSites a b m).card, canonicalColorSector a b m (ne_of_lt hab),
    canonicalCoordinate a b m, canonicalSector_recover a b m (ne_of_lt hab),
    canonicalSite_strictMono a b m⟩

#print axioms colorSector_universal

end
end FCP.BFSSFixed52
