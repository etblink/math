import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorSparseExtension
import Mathlib.Data.Finset.Sort

/-! Executable little-endian sector emission for plane 01. Small layout
certificates specify the ordered active sites and their inverse lookup.
No frozen seed coefficient is assumed in this module. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
open OAI.BFSSQuantum FCP.BFSSMSYPackedMask FCP.BFSSMSYPackedColor
open scoped BigOperators

def encodeColorBitsExec (n : ℕ) (f : Fin n → Bool) : Fin (2 ^ n) :=
  ((BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn).toFin

theorem encodeColorBitsExec_bit (n : ℕ) (f : Fin n → Bool) (i : Fin n) :
    (encodeColorBitsExec n f).val.testBit i.val = f i := by
  change ((BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn).getLsbD i.val = f i
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  have hi : i.val < (List.ofFn f).length := by simpa only [List.length_ofFn] using i.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  change (List.ofFn f)[i.val]'hi = f i
  exact List.getElem_ofFn hi

#print axioms encodeColorBitsExec_bit

theorem encodeColorBitsExec_eq (n : ℕ) (f : Fin n → Bool) :
    encodeColorBitsExec n f = encodeColorBits n f := by
  apply colorMask_ext
  intro i
  rw [encodeColorBitsExec_bit, encodeColorBits_bit]

#print axioms encodeColorBitsExec_eq

/-- The executable input layout. Its proof fields are erased by evaluation. -/
structure Plane01Layout (k : ℕ) where
  representative : Occupation
  site : Fin k → Fin 8
  index : Fin 8 → Option (Fin k)
  index_site : ∀ i, index (site i) = some i
  site_index : ∀ j i, index j = some i → site i = j
  inactive_equal : ∀ j, index j = none →
    representative.val.testBit (colorModeAt j 0).val =
      representative.val.testBit (colorModeAt j 1).val
  active_ne : ∀ j i, index j = some i →
    representative.val.testBit (colorModeAt j 0).val ≠
      representative.val.testBit (colorModeAt j 1).val
  ordered : StrictMono site

def Plane01Layout.embedding {k : ℕ} (L : Plane01Layout k) : Fin k ↪ Fin 8 :=
  ⟨L.site, fun i j h => Option.some.inj
    ((L.index_site i).symm.trans ((congrArg L.index h).trans (L.index_site j)))⟩

theorem plane01Layout_image {k : ℕ} (L : Plane01Layout k) (j : Fin 8) :
    j ∈ (Finset.univ : Finset (Fin k)).map L.embedding ↔
      ∃ i, L.index j = some i := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    change L.site i = j at hi
    exact ⟨i, (congrArg L.index hi).symm.trans (L.index_site i)⟩
  · rintro ⟨i, hi⟩
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, L.site_index j i hi⟩

#print axioms plane01Layout_image

def plane01Bit {k : ℕ} (L : Plane01Layout k) (u : Fin (2 ^ k))
    (j : Fin 8) (a : Fin 3) : Bool :=
  match L.index j with
  | none => L.representative.val.testBit (colorModeAt j a).val
  | some i =>
    if a = 0 then Bool.not (u.val.testBit i.val)
    else if a = 1 then u.val.testBit i.val
    else L.representative.val.testBit (colorModeAt j a).val

def plane01Mask {k : ℕ} (L : Plane01Layout k) (u : Fin (2 ^ k)) : Occupation :=
  encodeColorBitsExec 24 (fun t => plane01Bit L u (colorModeSite t) (colorModeColor t))

private theorem site_mode (j : Fin 8) (a : Fin 3) :
    colorModeSite (colorModeAt j a) = j := by
  apply Fin.ext
  change (3 * j.val + a.val) / 3 = j.val
  have ha := a.isLt
  omega

private theorem color_mode (j : Fin 8) (a : Fin 3) :
    colorModeColor (colorModeAt j a) = a := by
  apply Fin.ext
  change (3 * j.val + a.val) % 3 = a.val
  have ha := a.isLt
  omega

theorem plane01Mask_bit {k : ℕ} (L : Plane01Layout k) (u : Fin (2 ^ k))
    (j : Fin 8) (a : Fin 3) :
    (plane01Mask L u).val.testBit (colorModeAt j a).val = plane01Bit L u j a := by
  unfold plane01Mask
  rw [encodeColorBitsExec_bit, site_mode, color_mode]

#print axioms plane01Mask_bit

theorem plane01Mask_active {k : ℕ} (L : Plane01Layout k) (u : Fin (2 ^ k))
    (j : Fin 8) :
    ((plane01Mask L u).val.testBit (colorModeAt j 0).val ≠
      (plane01Mask L u).val.testBit (colorModeAt j 1).val) ↔
      j ∈ (Finset.univ : Finset (Fin k)).map L.embedding := by
  rw [plane01Layout_image, plane01Mask_bit, plane01Mask_bit]
  cases hi : L.index j with
  | none =>
    have he : plane01Bit L u j 0 = plane01Bit L u j 1 := by
      simpa only [plane01Bit, hi] using L.inactive_equal j hi
    constructor
    · intro hn
      exact (hn he).elim
    · rintro ⟨i, h⟩
      cases h
  | some i =>
    have hn : plane01Bit L u j 0 ≠ plane01Bit L u j 1 := by
      have h0 : plane01Bit L u j 0 = Bool.not (u.val.testBit i.val) := by
        unfold plane01Bit
        rw [hi] <;> rfl
      have h1 : plane01Bit L u j 1 = u.val.testBit i.val := by
        unfold plane01Bit
        rw [hi] <;> rfl
      rw [h0, h1]
      cases u.val.testBit i.val <;> decide
    exact ⟨fun _ => ⟨i, rfl⟩, fun _ => hn⟩

#print axioms plane01Mask_active

theorem plane01Mask_qbit {k : ℕ} (L : Plane01Layout k) (u : Fin (2 ^ k)) (i : Fin k) :
    (plane01Mask L u).val.testBit (colorModeAt (L.site i) 1).val = u.val.testBit i.val := by
  rw [plane01Mask_bit]
  unfold plane01Bit
  rw [L.index_site] <;> rfl

#print axioms plane01Mask_qbit

private theorem mode_val_eq (j l : Fin 8) (a b : Fin 3) :
    (colorModeAt j a).val = (colorModeAt l b).val ↔ j = l ∧ a = b := by
  constructor
  · intro h
    have he : colorModeAt j a = colorModeAt l b := Fin.ext h
    exact ⟨(site_mode j a).symm.trans ((congrArg colorModeSite he).trans (site_mode l b)),
      (color_mode j a).symm.trans ((congrArg colorModeColor he).trans (color_mode l b))⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem plane01Bit_offsite {k : ℕ} (L : Plane01Layout k) (u : Fin (2 ^ k))
    (i : Fin k) (j : Fin 8) (a : Fin 3) (hj : L.site i ≠ j) :
    plane01Bit L (xorMask (n := k) u i) j a = plane01Bit L u j a := by
  cases hi : L.index j with
  | none => simp only [plane01Bit, hi]
  | some l =>
    have hn : i.val ≠ l.val := by
      intro h
      have he : i = l := Fin.ext h
      exact hj ((congrArg L.site he).trans (L.site_index j l hi))
    have hb : (xorMask (n := k) u i).val.testBit l.val = u.val.testBit l.val := by
      simp [xorMask_bit, hn]
    simp only [plane01Bit, hi, hb]

theorem plane01Mask_predecessor {k : ℕ} (L : Plane01Layout k)
    (u : Fin (2 ^ k)) (i : Fin k) :
    colorPairPredecessor (plane01Mask L u) (colorModeAt (L.site i) 0)
      (colorModeAt (L.site i) 1) = plane01Mask L (xorMask (n := k) u i) := by
  apply colorMask_ext
  intro t
  obtain ⟨j, a, rfl⟩ : ∃ (j : Fin 8) (a : Fin 3), colorModeAt j a = t :=
    ⟨colorModeSite t, colorModeColor t, colorMode_decompose t⟩
  rw [colorPairPredecessor, xorMask_bit, xorMask_bit, plane01Mask_bit, plane01Mask_bit]
  simp only [mode_val_eq]
  by_cases hj : L.site i = j
  · subst j
    fin_cases a <;> simp [plane01Bit, L.index_site, xorMask_bit]
  · rw [plane01Bit_offsite L u i j a hj]
    simp [hj]

#print axioms plane01Mask_predecessor

private theorem plane01Spectator (m : Occupation) (j : Fin 8) :
    colorSpectatorSign m (colorModeAt j 0) (colorModeAt j 1) = colorBitSign false := by
  have h : (colorModeAt j (1 : Fin 3)).val ≠ (colorModeAt j (0 : Fin 3)).val + 2 := by
    change 3 * j.val + 1 ≠ 3 * j.val + 0 + 2
    omega
  rw [colorSpectatorSign, ite_eq_right h]
  rfl

def plane01Frame {k : ℕ} (L : Plane01Layout k) : ColorSector k 0 1 where
  site := L.embedding
  embedMask := plane01Mask L
  spectator := fun _ => false
  active := plane01Mask_active L
  qbit := plane01Mask_qbit L
  predecessor := plane01Mask_predecessor L
  spectator_eq := fun u i => plane01Spectator (plane01Mask L u) (L.site i)

theorem plane01Mask_injective {k : ℕ} (L : Plane01Layout k) :
    Function.Injective (plane01Mask L) := by
  intro u v h
  apply colorMask_ext
  intro i
  rw [← plane01Mask_qbit L u i, ← plane01Mask_qbit L v i, h]

#print axioms plane01Mask_injective

theorem plane01Twist_one {k : ℕ} (u : Fin (2 ^ k)) :
    sectorTwist (fun _ : Fin k => false) u = 1 := by
  unfold sectorTwist
  apply Finset.prod_eq_one
  intro i _
  unfold sectorFactor
  split <;> rfl

#print axioms plane01Twist_one

/-- No choice, finite-set sorting or sign computation is needed in this emitter. -/
def emitPlane01Records {k : ℕ} (L : Plane01Layout k) (c : ℤ)
    (v : Fin (2 ^ k) → ℤ) : List (ℕ × ℤ) :=
  (List.ofFn fun u => ((plane01Mask L u).val, c * v u)).filter
    fun r => decide (r.2 ≠ 0)

theorem emitPlane01Records_eq {k : ℕ} (L : Plane01Layout k) (c : ℤ)
    (v : Fin (2 ^ k) → ℤ) :
    emitPlane01Records L c v = sectorSparseRecords (plane01Frame L) c v := by
  unfold emitPlane01Records sectorSparseRecords sectorDenseRecords
  have he : (fun u : Fin (2 ^ k) => ((plane01Mask L u).val, c * v u)) =
      (fun u : Fin (2 ^ k) => (((plane01Frame L).embedMask u).val,
        sectorTwist (plane01Frame L).spectator u * (c * v u))) := by
    funext u
    change ((plane01Mask L u).val, c * v u) =
      ((plane01Mask L u).val, sectorTwist (fun _ : Fin k => false) u * (c * v u))
    rw [plane01Twist_one, one_mul]
  rw [he]

#print axioms emitPlane01Records_eq

theorem emitPlane01Records_residual_zero {k : ℕ} (L : Plane01Layout k) (c : ℤ)
    (v : Fin (2 ^ k) → ℤ) (hz : ∀ u, templateResidual (k := k) v u = 0)
    (m : Occupation) :
    colorPairedResidual (fun t => recordSum t.val (emitPlane01Records L c v)) 0 1 m = 0 := by
  have h := sectorExtension_residual_zero (plane01Frame L) (by decide)
    (plane01Mask_injective L) c v hz m
  change colorPairedResidual (fun t => recordSum t.val
    (sectorSparseRecords (plane01Frame L) c v)) 0 1 m = 0 at h
  rw [emitPlane01Records_eq]
  exact h

#print axioms emitPlane01Records_residual_zero

end FCP.BFSSFixed52
