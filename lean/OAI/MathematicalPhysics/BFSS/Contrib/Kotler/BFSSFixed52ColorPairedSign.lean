import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorResidual

/-! Eliminate the common prefix parity and pair the exact even/odd source terms.
All statements hold on arbitrary 24-bit occupations, independently of the frozen seed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
open OAI.BFSSQuantum FCP.BFSSMSYPackedMask
open FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSMSYPackedColor
open scoped BigOperators

def colorBitSign (b : Bool) : ℤ := if b then -1 else 1

private def prefixParity (d x : ℕ) : ℤ := (-1) ^ recursivePopcount d x

private theorem masked_count (n d x : ℕ) :
    recursivePopcount n (x &&& (2 ^ d - 1)) =
      recursivePopcount (min n d) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [recursivePopcount, ih, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases h : n < d
    · have h1 : min n d = n := min_eq_left (by omega)
      have h2 : min (n + 1) d = n + 1 := min_eq_left (by omega)
      simp only [h1, h2, decide_eq_true h, Bool.and_true, recursivePopcount]
    · have h1 : min n d = d := min_eq_right (by omega)
      have h2 : min (n + 1) d = d := min_eq_right (by omega)
      simp [h1, h2, h]

private theorem byteSign_prefix (m : Occupation) (d : ℕ) (hd : d ≤ 24) :
    byteSign m d = prefixParity d m.val := by
  rw [byteSign_eq]
  unfold compactSign prefixParity
  rw [masked_count, min_eq_right hd]

private theorem bitSign_pow (b : Bool) :
    (-1 : ℤ) ^ (if b then (1 : ℕ) else 0) = colorBitSign b := by
  cases b <;> decide

private theorem prefixParity_step (d x : ℕ) :
    prefixParity (d + 1) x = prefixParity d x * colorBitSign (x.testBit d) := by
  unfold prefixParity
  rw [recursivePopcount, pow_add, bitSign_pow]

private theorem prefixParity_square (d x : ℕ) :
    prefixParity d x * prefixParity d x = 1 := by
  unfold prefixParity
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private theorem xor_bit_self (m : Occupation) (i : Fin 24) :
    (xorMask (n := 24) m i).val.testBit i.val = !(m.val.testBit i.val) := by
  rw [xorMask_bit, decide_eq_true rfl]
  cases m.val.testBit i.val <;> rfl

private theorem xor_bit_other (m : Occupation) (i : Fin 24) (d : ℕ)
    (h : i.val ≠ d) (hd : d < 24) :
    (xorMask (n := 24) m i).val.testBit d = m.val.testBit d := by
  change (xorMask (n := 24) m i).val.testBit (⟨d, hd⟩ : Fin 24).val = _
  rw [xorMask_bit]
  simp [h]

private theorem count_xor_below (m : Occupation) (i : Fin 24) (d : ℕ)
    (h : d ≤ i.val) :
    recursivePopcount d (xorMask (n := 24) m i).val = recursivePopcount d m.val := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hb := i.isLt
    simp only [recursivePopcount, ih (by omega : d ≤ i.val),
      xor_bit_other m i d (by omega) (by omega)]

def colorPairPredecessor (m : Occupation) (p q : Fin 24) : Occupation :=
  xorMask (n := 24) (xorMask (n := 24) m p) q

def colorSpectatorSign (m : Occupation) (p q : Fin 24) : ℤ :=
  if q.val = p.val + 2 then colorBitSign (m.val.testBit (p.val + 1)) else 1

private theorem even_prefix_product (m : Occupation) (p q : Fin 24)
    (hpq : p.val < q.val) (hclose : q.val ≤ p.val + 2) :
    prefixParity q.val (colorPairPredecessor m p q).val *
      prefixParity p.val (xorMask (n := 24) m p).val =
        colorBitSign (!(m.val.testBit p.val)) * colorSpectatorSign m p q := by
  let mid := xorMask (n := 24) m p
  let prev := xorMask (n := 24) mid q
  have hp : p.val < 24 := p.isLt
  have hq : q.val < 24 := q.isLt
  have hpre : prefixParity p.val prev.val = prefixParity p.val mid.val := by
    unfold prefixParity
    exact congrArg (fun k : ℕ => (-1 : ℤ) ^ k)
      (count_xor_below mid q p.val (by omega))
  have hpbit : prev.val.testBit p.val = !(m.val.testBit p.val) := by
    change (xorMask (n := 24) mid q).val.testBit p.val = _
    rw [xor_bit_other mid q p.val (by omega) hp]
    exact xor_bit_self m p
  have hs : prefixParity q.val prev.val =
      prefixParity p.val prev.val * colorBitSign (!(m.val.testBit p.val)) *
        colorSpectatorSign m p q := by
    have h : q.val = p.val + 1 ∨ q.val = p.val + 2 := by omega
    rcases h with h1 | h2
    · have hn : q.val ≠ p.val + 2 := by omega
      rw [colorSpectatorSign, if_neg hn, h1, prefixParity_step, hpbit, mul_one]
    · have hbetween : prev.val.testBit (p.val + 1) = m.val.testBit (p.val + 1) := by
        change (xorMask (n := 24) mid q).val.testBit (p.val + 1) = _
        rw [xor_bit_other mid q (p.val + 1) (by omega) (by omega)]
        exact xor_bit_other m p (p.val + 1) (by omega) (by omega)
      rw [colorSpectatorSign, if_pos h2, h2,
        show p.val + 2 = (p.val + 1) + 1 by omega,
        prefixParity_step, prefixParity_step, hpbit, hbetween]
  change prefixParity q.val prev.val * prefixParity p.val mid.val = _
  rw [hs, hpre]
  calc
    _ = (prefixParity p.val mid.val * prefixParity p.val mid.val) *
        (colorBitSign (!(m.val.testBit p.val)) * colorSpectatorSign m p q) := by ring
    _ = _ := by rw [prefixParity_square, one_mul]

private theorem pair_sign_identity (a b : Bool) (x y : ℤ) :
    x * (colorBitSign (!a) * y) *
        (1 - colorBitSign (!b) * colorBitSign (!a)) =
      if a = b then 0 else 2 * colorBitSign b * y * x := by
  cases a <;> cases b <;> simp [colorBitSign]
  all_goals ring

/-- The exact paired Majorana gather: empty/doubly occupied modes cancel;
single occupation leaves the signed local exchange coefficient. -/
theorem color_pair_byte_paired (f : Occupation → ℤ) (m : Occupation)
    (p q : Fin 24) (hpq : p.val < q.val) (hclose : q.val ≤ p.val + 2) :
    colorPairByte f (p, 0) (q, 0) m - colorPairByte f (p, 1) (q, 1) m =
      if m.val.testBit p.val = m.val.testBit q.val then 0
      else 2 * colorBitSign (m.val.testBit q.val) * colorSpectatorSign m p q *
        f (colorPairPredecessor m p q) := by
  let mid := xorMask (n := 24) m p
  let prev := xorMask (n := 24) mid q
  have hp : p.val < 24 := p.isLt
  have hq : q.val < 24 := q.isLt
  have hpbit : mid.val.testBit p.val = !(m.val.testBit p.val) :=
    xor_bit_self m p
  have hqbit : prev.val.testBit q.val = !(m.val.testBit q.val) := by
    change (xorMask (n := 24) mid q).val.testBit q.val = _
    rw [xor_bit_self]
    change !(xorMask (n := 24) m p).val.testBit q.val = _
    rw [xor_bit_other m p q.val (by omega) hq]
  change f prev * byteSign prev q.val * byteSign mid p.val -
    f prev * byteSign prev (q.val + 1) * byteSign mid (p.val + 1) = _
  rw [byteSign_prefix prev q.val (by omega), byteSign_prefix mid p.val (by omega),
    byteSign_prefix prev (q.val + 1) (by omega),
    byteSign_prefix mid (p.val + 1) (by omega),
    prefixParity_step q.val prev.val, prefixParity_step p.val mid.val]
  calc
    _ = f prev * (prefixParity q.val prev.val * prefixParity p.val mid.val) *
        (1 - colorBitSign (prev.val.testBit q.val) * colorBitSign (mid.val.testBit p.val)) := by
      ring
    _ = _ := by
      have he := even_prefix_product m p q hpq hclose
      change prefixParity q.val prev.val * prefixParity p.val mid.val = _ at he
      rw [he, hqbit, hpbit]
      change f prev * (colorBitSign (!(m.val.testBit p.val)) * colorSpectatorSign m p q) *
        (1 - colorBitSign (!(m.val.testBit q.val)) * colorBitSign (!(m.val.testBit p.val))) = _
      exact pair_sign_identity (m.val.testBit p.val) (m.val.testBit q.val)
        (f prev) (colorSpectatorSign m p q)

#print axioms color_pair_byte_paired


/-- The eight spin pairs share their arithmetic mode across both Majorana phases. -/
def colorModeAt (j : Fin 8) (a : Fin 3) : Fin 24 :=
  ⟨3 * j.val + a.val, by
    have hj := j.isLt
    have ha := a.isLt
    omega⟩

private theorem arithmeticLabel_pair (j : Fin 8) (a : Fin 3) (e : Fin 2) :
    arithmeticLabel (spinPairEquiv.symm (j, e)) a = (colorModeAt j a, e) := by
  fin_cases j <;> fin_cases a <;> fin_cases e <;> decide +kernel

private theorem colorPhase_even (j : Fin 8) :
    colorPhaseSign (spinPairEquiv.symm (j, (0 : Fin 2))) = 1 := by
  fin_cases j <;> decide +kernel

private theorem colorPhase_odd (j : Fin 8) :
    colorPhaseSign (spinPairEquiv.symm (j, (1 : Fin 2))) = -1 := by
  fin_cases j <;> decide +kernel

private theorem sum_spin_pairs (F : SpinIndex → ℤ) :
    (∑ s : SpinIndex, F s) =
      ∑ j : Fin 8, (F (spinPairEquiv.symm (j, (0 : Fin 2))) +
        F (spinPairEquiv.symm (j, (1 : Fin 2)))) := by
  calc
    _ = ∑ je : Fin 8 × Fin 2, F (spinPairEquiv.symm je) :=
      Fintype.sum_equiv spinPairEquiv F (fun je => F (spinPairEquiv.symm je))
        (fun s => (congrArg F (spinPairEquiv.symm_apply_apply s)).symm)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two]

def colorPairedResidual (f : Occupation → ℤ) (a b : Fin 3) (m : Occupation) : ℤ :=
  ∑ j : Fin 8,
    let p := colorModeAt j a
    let q := colorModeAt j b
    if m.val.testBit p.val = m.val.testBit q.val then 0
    else 2 * colorBitSign (m.val.testBit q.val) * colorSpectatorSign m p q *
      f (colorPairPredecessor m p q)

theorem colorByteResidual_eq_paired (f : Occupation → ℤ) (a b : Fin 3)
    (m : Occupation) (hab : a.val < b.val) :
    colorByteResidual f a b m = colorPairedResidual f a b m := by
  unfold colorByteResidual colorPairedResidual
  rw [sum_spin_pairs]
  apply Finset.sum_congr rfl
  intro j _
  simp only [arithmeticLabel_pair, colorPhase_even, colorPhase_odd, one_mul, neg_one_mul,
    ← sub_eq_add_neg]
  apply color_pair_byte_paired
  · change 3 * j.val + a.val < 3 * j.val + b.val
    omega
  · have ha := a.isLt
    have hb := b.isLt
    change 3 * j.val + b.val ≤ 3 * j.val + a.val + 2
    omega

#print axioms colorByteResidual_eq_paired

theorem packedColorPlane_paired_at (f : Occupation → ℤ) (a b : Fin 3)
    (m : Occupation) (hab : a.val < b.val) :
    packedColorPlane a b (integerPacked f) m = (colorPairedResidual f a b m : ℂ) := by
  rw [packedColorPlane_integer_at, ← colorByteResidual_eq, colorByteResidual_eq_paired f a b m hab]

#print axioms packedColorPlane_paired_at

end FCP.BFSSFixed52
