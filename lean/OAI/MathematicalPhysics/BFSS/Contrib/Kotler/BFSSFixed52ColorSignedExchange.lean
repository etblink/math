import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorCanonicalSector

/-! Signed color exchange for arbitrary packed integer coefficient functions.
The frozen seed equality is a separate certificate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
noncomputable section
open OAI.BFSSQuantum FCP.BFSSMSYPackedMask FCP.BFSSMSYPackedColor
open scoped BigOperators

def exchangeColor (a : Fin 3) : Fin 3 :=
  if a = 0 then 0 else if a = 1 then 2 else 1

def exchangeMode (t : Fin 24) : Fin 24 :=
  colorModeAt (colorModeSite t) (exchangeColor (colorModeColor t))

theorem exchangeMode_at (j : Fin 8) (a : Fin 3) :
    exchangeMode (colorModeAt j a) = colorModeAt j (exchangeColor a) := by
  fin_cases j <;> fin_cases a <;> decide +kernel

#print axioms exchangeMode_at

theorem exchangeMode_involution (t : Fin 24) :
    exchangeMode (exchangeMode t) = t := by
  fin_cases t <;> decide +kernel

#print axioms exchangeMode_involution

def exchangeMask (m : Occupation) : Occupation :=
  encodeColorBits 24 (fun t => m.val.testBit (exchangeMode t).val)

theorem exchangeMask_bit (m : Occupation) (t : Fin 24) :
    (exchangeMask m).val.testBit t.val = m.val.testBit (exchangeMode t).val :=
  encodeColorBits_bit 24 _ t

#print axioms exchangeMask_bit

theorem exchangeMask_involution (m : Occupation) :
    exchangeMask (exchangeMask m) = m := by
  apply colorMask_ext
  intro t
  rw [exchangeMask_bit, exchangeMask_bit, exchangeMode_involution]

#print axioms exchangeMask_involution

private theorem exchange_bit0 (m : Occupation) (j : Fin 8) :
    (exchangeMask m).val.testBit (colorModeAt j 0).val =
      m.val.testBit (colorModeAt j 0).val := by
  rw [exchangeMask_bit, exchangeMode_at]; rfl

private theorem exchange_bit1 (m : Occupation) (j : Fin 8) :
    (exchangeMask m).val.testBit (colorModeAt j 1).val =
      m.val.testBit (colorModeAt j 2).val := by
  rw [exchangeMask_bit, exchangeMode_at]; rfl

private theorem exchange_bit2 (m : Occupation) (j : Fin 8) :
    (exchangeMask m).val.testBit (colorModeAt j 2).val =
      m.val.testBit (colorModeAt j 1).val := by
  rw [exchangeMask_bit, exchangeMode_at]; rfl

theorem exchangeMask_xor (m : Occupation) (p : Fin 24) :
    exchangeMask (xorMask m p) = xorMask (exchangeMask m) (exchangeMode p) := by
  apply colorMask_ext
  intro k
  rw [exchangeMask_bit, xorMask_bit, xorMask_bit, exchangeMask_bit]
  have he : p.val = (exchangeMode k).val ↔ (exchangeMode p).val = k.val := by
    constructor
    · intro h
      have hh : p = exchangeMode k := Fin.ext h
      have ht := congrArg exchangeMode hh
      rw [exchangeMode_involution] at ht
      exact congrArg Fin.val ht
    · intro h
      have hh : exchangeMode p = k := Fin.ext h
      have ht := congrArg exchangeMode hh
      rw [exchangeMode_involution] at ht
      exact congrArg Fin.val ht
  rw [show decide (p.val = (exchangeMode k).val) =
    decide ((exchangeMode p).val = k.val) by simp [he]]

#print axioms exchangeMask_xor

def exchangePred01 (m : Occupation) (j : Fin 8) : Occupation :=
  colorPairPredecessor m (colorModeAt j 0) (colorModeAt j 1)

theorem exchangeMask_pred01 (m : Occupation) (j : Fin 8) :
    exchangeMask (exchangePred01 m j) =
      colorPairPredecessor (exchangeMask m) (colorModeAt j 0) (colorModeAt j 2) := by
  simp [exchangePred01, colorPairPredecessor, exchangeMask_xor, exchangeMode_at, exchangeColor]

#print axioms exchangeMask_pred01

private theorem mode_ne_color (j k : Fin 8) (a b : Fin 3) (h : a ≠ b) :
    (colorModeAt j a).val ≠ (colorModeAt k b).val := by
  have ha := a.isLt
  have hb := b.isLt
  have hn : a.val ≠ b.val := fun e => h (Fin.ext e)
  change 3 * j.val + a.val ≠ 3 * k.val + b.val
  omega

private theorem mode_ne_site (j k : Fin 8) (a b : Fin 3) (h : j ≠ k) :
    (colorModeAt j a).val ≠ (colorModeAt k b).val := by
  have ha := a.isLt
  have hb := b.isLt
  have hn : j.val ≠ k.val := fun e => h (Fin.ext e)
  change 3 * j.val + a.val ≠ 3 * k.val + b.val
  omega

private theorem pred01_bit1 (m : Occupation) (j k : Fin 8) :
    (exchangePred01 m j).val.testBit (colorModeAt k 1).val =
      (m.val.testBit (colorModeAt k 1).val ^^ decide (j = k)) := by
  have h0 := mode_ne_color j k 0 1 (by decide)
  by_cases h : j = k
  · subst k
    simp [exchangePred01, colorPairPredecessor, xorMask_bit, h0]
  · have h1 := mode_ne_site j k 1 1 h
    simp [exchangePred01, colorPairPredecessor, xorMask_bit, h0, h1, h]

private theorem pred01_bit2 (m : Occupation) (j k : Fin 8) :
    (exchangePred01 m j).val.testBit (colorModeAt k 2).val =
      m.val.testBit (colorModeAt k 2).val := by
  have h0 := mode_ne_color j k 0 2 (by decide)
  have h1 := mode_ne_color j k 1 2 (by decide)
  simp [exchangePred01, colorPairPredecessor, xorMask_bit, h0, h1]

def exchangeFactor (m : Occupation) (j : Fin 8) : ℤ :=
  colorBitSign (m.val.testBit (colorModeAt j 1).val &&
    m.val.testBit (colorModeAt j 2).val)

def exchangeSign (m : Occupation) : ℤ :=
  ∏ j : Fin 8, exchangeFactor m j

private theorem bitSign_square (b : Bool) : colorBitSign b * colorBitSign b = 1 := by
  cases b <;> decide

theorem exchangeSign_square (m : Occupation) :
    exchangeSign m * exchangeSign m = 1 := by
  unfold exchangeSign
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun j _ => bitSign_square _)

#print axioms exchangeSign_square

theorem exchangeSign_invariant (m : Occupation) :
    exchangeSign (exchangeMask m) = exchangeSign m := by
  unfold exchangeSign
  apply Finset.prod_congr rfl
  intro j _
  change colorBitSign ((exchangeMask m).val.testBit (colorModeAt j 1).val &&
    (exchangeMask m).val.testBit (colorModeAt j 2).val) = exchangeFactor m j
  rw [exchange_bit1, exchange_bit2]
  unfold exchangeFactor
  rw [Bool.and_comm]

#print axioms exchangeSign_invariant

private theorem exchangeFactor_other (m : Occupation) (j k : Fin 8) (h : j ≠ k) :
    exchangeFactor (exchangePred01 m j) k = exchangeFactor m k := by
  simp [exchangeFactor, pred01_bit1, pred01_bit2, h]

private theorem exchangeFactor_local (m : Occupation) (j : Fin 8) :
    exchangeFactor (exchangePred01 m j) j =
      colorBitSign (m.val.testBit (colorModeAt j 2).val) * exchangeFactor m j := by
  unfold exchangeFactor
  rw [pred01_bit1, pred01_bit2, decide_eq_true rfl]
  cases m.val.testBit (colorModeAt j 1).val <;>
    cases m.val.testBit (colorModeAt j 2).val <;> decide

theorem exchangeSign_pred01 (m : Occupation) (j : Fin 8) :
    exchangeSign (exchangePred01 m j) =
      colorBitSign (m.val.testBit (colorModeAt j 2).val) * exchangeSign m := by
  have hrest : (∏ k ∈ (Finset.univ : Finset (Fin 8)).erase j,
      exchangeFactor (exchangePred01 m j) k) =
      ∏ k ∈ (Finset.univ : Finset (Fin 8)).erase j, exchangeFactor m k := by
    apply Finset.prod_congr rfl
    intro k hk
    exact exchangeFactor_other m j k (Ne.symm (Finset.mem_erase.mp hk).1)
  unfold exchangeSign
  calc
    _ = exchangeFactor (exchangePred01 m j) j *
        (∏ k ∈ (Finset.univ : Finset (Fin 8)).erase j,
          exchangeFactor (exchangePred01 m j) k) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
    _ = colorBitSign (m.val.testBit (colorModeAt j 2).val) *
        (exchangeFactor m j *
          (∏ k ∈ (Finset.univ : Finset (Fin 8)).erase j, exchangeFactor m k)) := by
      rw [exchangeFactor_local, hrest, mul_assoc]
    _ = _ := congrArg (fun z : ℤ => colorBitSign (m.val.testBit (colorModeAt j 2).val) * z)
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j))

#print axioms exchangeSign_pred01

private theorem spectator01 (m : Occupation) (j : Fin 8) :
    colorSpectatorSign m (colorModeAt j 0) (colorModeAt j 1) = 1 := by
  have h : (colorModeAt j 1).val ≠ (colorModeAt j 0).val + 2 := by
    change 3 * j.val + 1 ≠ (3 * j.val + 0) + 2
    omega
  exact ite_eq_right h

private theorem spectator02 (m : Occupation) (j : Fin 8) :
    colorSpectatorSign m (colorModeAt j 0) (colorModeAt j 2) =
      colorBitSign (m.val.testBit (colorModeAt j 1).val) := by
  exact ite_eq_left (show (colorModeAt j 2).val = (colorModeAt j 0).val + 2 by rfl)

theorem colorPairedResidual_exchange (f g : Occupation → ℤ)
    (h : ∀ m, g (exchangeMask m) = exchangeSign m * f m) (m : Occupation) :
    colorPairedResidual g 0 2 (exchangeMask m) =
      exchangeSign m * colorPairedResidual f 0 1 m := by
  unfold colorPairedResidual
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [exchange_bit0, exchange_bit2, spectator02, exchange_bit1, spectator01]
  change (if m.val.testBit (colorModeAt j 0).val =
      m.val.testBit (colorModeAt j 1).val then 0
    else 2 * colorBitSign (m.val.testBit (colorModeAt j 1).val) *
      colorBitSign (m.val.testBit (colorModeAt j 2).val) *
      g (colorPairPredecessor (exchangeMask m) (colorModeAt j 0) (colorModeAt j 2))) =
    exchangeSign m * (if m.val.testBit (colorModeAt j 0).val =
      m.val.testBit (colorModeAt j 1).val then 0
    else 2 * colorBitSign (m.val.testBit (colorModeAt j 1).val) * 1 *
      f (exchangePred01 m j))
  by_cases he : m.val.testBit (colorModeAt j 0).val =
      m.val.testBit (colorModeAt j 1).val
  · simp [he]
  · simp only [ite_eq_right he]
    rw [← exchangeMask_pred01, h, exchangeSign_pred01]
    calc
      _ = (colorBitSign (m.val.testBit (colorModeAt j 2).val) *
          colorBitSign (m.val.testBit (colorModeAt j 2).val)) *
          (exchangeSign m * (2 * colorBitSign (m.val.testBit (colorModeAt j 1).val) *
            1 * f (exchangePred01 m j))) := by ring
      _ = _ := by rw [bitSign_square, one_mul]

#print axioms colorPairedResidual_exchange

theorem packedPlane02_zero_of_signed_exchange (f : Occupation → ℤ)
    (hs : ∀ m, f (exchangeMask m) = exchangeSign m * f m)
    (hz : ∀ m, packedColorPlane (0 : Fin 3) (1 : Fin 3) (integerPacked f) m = 0)
    (m : Occupation) : packedColorPlane (0 : Fin 3) (2 : Fin 3) (integerPacked f) m = 0 := by
  have he := colorPairedResidual_exchange f f hs (exchangeMask m)
  rw [exchangeMask_involution] at he
  calc
    packedColorPlane (0 : Fin 3) (2 : Fin 3) (integerPacked f) m =
        (colorPairedResidual f 0 2 m : ℂ) :=
      packedColorPlane_paired_at f 0 2 m (by decide)
    _ = (exchangeSign (exchangeMask m) : ℂ) *
        (colorPairedResidual f 0 1 (exchangeMask m) : ℂ) := by
      rw [he, Int.cast_mul]
    _ = (exchangeSign (exchangeMask m) : ℂ) *
        packedColorPlane (0 : Fin 3) (1 : Fin 3) (integerPacked f) (exchangeMask m) := by
      rw [packedColorPlane_paired_at f 0 1 (exchangeMask m) (by decide)]
    _ = 0 := by rw [hz (exchangeMask m), mul_zero]

#print axioms packedPlane02_zero_of_signed_exchange

end
end FCP.BFSSFixed52
