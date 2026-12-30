import ChargeProjectors
import AnchorSwap

/-! LOCAL CANDIDATE, not qualified. Columns of the literal Yukawa contraction in packed coordinates.

`packK a i` is the sixteen-term contraction of the literal `K_{a,i}` on packed coordinates, for every
colour `a` and spatial label `i` (`packK_literal`). `packK_column` gives its value on a basis vector: each
term flips two bits, with a power of `i` whose exponent `expo` lives in `ZMod 4`. The part that depends on
the mask is twice a `ZMod 2`-linear form in the bits. -/

set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

namespace FCP.PackedColumns
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.BFSSMSYPackedMask FCP.BFSSMSYPackedCarrier FCP.BFSSMSYPackedBilinear
open FCP.BFSSMSYNormalizedToggle
open FCP.ChargeProjectors (tg sg e1 γ_entry)
open Finset

/-! ### Powers of `i` -/

/-- `i^z`. -/
def ip (z : ZMod 4) : ℂ := Complex.I ^ z.val
theorem ip_add (x y : ZMod 4) : ip (x + y) = ip x * ip y := by
  have h : ∀ x y : ZMod 4, (x + y).val = (x.val + y.val) % 4 := by decide
  unfold ip; rw [h, ← pow_add, ← Complex.I_pow_eq_pow_mod]
theorem ip_zero : ip 0 = 1 := pow_zero _
theorem ip_one : ip 1 = Complex.I := pow_one _
theorem ip_two : ip 2 = -1 := Complex.I_sq
theorem ip_norm (z : ZMod 4) : ‖ip z‖ = 1 := by unfold ip; rw [norm_pow, Complex.norm_I, one_pow]
theorem ip_neg (z : ZMod 4) : ip (-z) * ip z = 1 := by rw [← ip_add, neg_add_cancel, ip_zero]

/-- Doubling, `ZMod 2 → ZMod 4`. -/
def dbl (x : ZMod 2) : ZMod 4 := if x = 0 then 0 else 2
theorem dbl_add : ∀ x y : ZMod 2, dbl (x + y) = dbl x + dbl y := by decide

/-! ### Bits -/

/-- The bits of a mask, in `ZMod 2`. -/
def bits (m : Fin (2 ^ 24)) (k : Fin 24) : ZMod 2 := if m.val.testBit k.val then 1 else 0
/-- Parity of the occupied modes below `j`. -/
def low (b : Fin 24 → ZMod 2) (j : ℕ) : ZMod 2 := ∑ k : Fin 24, if k.val < j then b k else 0
/-- One flipped bit. -/
def flp (b : Fin 24 → ZMod 2) (i : Fin 24) : Fin 24 → ZMod 2 := fun k => b k + if k = i then 1 else 0

theorem bits_xor (m : Fin (2 ^ 24)) (i : Fin 24) : bits (xorMask m i) = flp (bits m) i := by
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  funext k
  unfold bits flp
  dsimp only
  rw [xorMask_bit]
  by_cases h : k = i
  · subst h
    rw [ite_eq_left rfl, decide_eq_true rfl]
    generalize m.val.testBit k.val = x
    cases x
    · rfl
    · exact two.symm
  · have : decide (i.val = k.val) = false := decide_eq_false fun e => h (Fin.ext e.symm)
    rw [this, Bool.xor_false, ite_eq_right h, add_zero]

theorem paritySign_ip (n : ℕ) : paritySign n = ip (dbl (n : ZMod 2)) := by
  induction n with
  | zero => simp [paritySign, dbl, ip_zero]
  | succ n ih => rw [paritySign_succ, ih, Nat.cast_succ, dbl_add, ip_add, show dbl 1 = 2 by decide, ip_two]; ring

theorem packedSign_ip (m : Fin (2 ^ 24)) (j : ℕ) : packedSign m j = ip (dbl (low (bits m) j)) := by
  unfold packedSign
  rw [paritySign_ip, popcount_low]
  refine congrArg (fun z => ip (dbl z)) ?_
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  unfold decodeMask decodeNat low bits
  rw [sum_filter]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-! ### One Majorana -/
section Generic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Gathering along an involution sends a basis vector to a multiple of a basis vector. -/
theorem gather_single (τ : ι → ι) (hτ : ∀ m, τ (τ m) = m) (w : ι → ℂ) (m : ι) :
    (WithLp.toLp 2 (fun k => (EuclideanSpace.single m (1 : ℂ)) (τ k) * w (τ k)) : EuclideanSpace ℂ ι) = w m • EuclideanSpace.single (τ m) 1 := by
  ext k
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  by_cases h : τ k = m
  · have : k = τ m := by rw [← h, hτ]
    rw [ite_eq_left h, ite_eq_left this, h]; ring
  · have : k ≠ τ m := fun e => h (by rw [e, hτ])
    rw [ite_eq_right h, ite_eq_right this]; ring
end Generic

theorem xor_xor (m : Fin (2 ^ 24)) (i : Fin 24) : xorMask (xorMask m i) i = m :=
  Fin.ext (by change (m.val ^^^ 2 ^ i.val) ^^^ 2 ^ i.val = m.val; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])

/-- Packed basis vector. -/
def em (m : Fin (2 ^ 24)) : PackedCoordinates := EuclideanSpace.single m 1

/-- The mode of spin `s`, colour `a`. -/
def md (s : Fin 16) (a : Fin 3) : Fin 24 := ⟨a.val + 3 * (s.val / 2), by omega⟩
theorem md_eq (s : Fin 16) (a : Fin 3) : colorModeEquiv ((spinPairEquiv s).1, a) = md s a := Fin.ext (packedMode_numeric s a)

/-- Exponent of a single normalized Majorana. -/
def ex1 (s : Fin 16) (a : Fin 3) (b : Fin 24 → ZMod 2) : ZMod 4 := (s.val % 2 : ℕ) + dbl (low b ((md s a).val + s.val % 2))

theorem action_column (s : Fin 16) (a : Fin 3) (m : Fin (2 ^ 24)) :
    packedAction s a (em m) = ip (ex1 s a (bits m)) • em (xorMask m (md s a)) := by
  have hs := (spinPair_numeric s).2
  unfold packedAction ex1
  rw [md_eq]
  by_cases h : (spinPairEquiv s).2 = (0 : Fin 2)
  · have h0 : s.val % 2 = 0 := by rw [← hs, h]; rfl
    rw [ite_eq_left h, h0]
    refine (gather_single (fun k => xorMask k (md s a)) (fun k => xor_xor k _) (packedEvenWeight (md s a)) m).trans ?_
    refine congrArg (· • _) ?_
    unfold packedEvenWeight; rw [packedSign_ip, Nat.cast_zero, zero_add, Nat.add_zero]
  · have h1 : s.val % 2 = 1 := by
      have : (spinPairEquiv s).2.val ≠ 0 := fun e => h (Fin.ext e)
      have := (spinPairEquiv s).2.isLt; omega
    rw [ite_eq_right h, h1]
    refine (gather_single (fun k => xorMask k (md s a)) (fun k => xor_xor k _) (packedOddWeight (md s a)) m).trans ?_
    refine congrArg (· • _) ?_
    unfold packedOddWeight; rw [packedSign_ip, ip_add, Nat.cast_one, ip_one]

/-! ### The literal contraction -/

/-- Two actions are linear. -/
theorem action_smul (s : Fin 16) (a : Fin 3) (z : ℂ) (c : PackedCoordinates) : packedAction s a (z • c) = z • packedAction s a c := by
  have g (i : Fin 24) (w : Fin (2 ^ 24) → ℂ) : packedWeighted i w (z • c) = z • packedWeighted i w c := by
    ext m; change z * c (xorMask m i) * w (xorMask m i) = z * (c (xorMask m i) * w (xorMask m i)); ring
  unfold packedAction packedEvenAction packedOddAction
  split_ifs <;> exact g _ _

/-- The literal contraction on packed coordinates. -/
def packK (a : Fin 3) (i : Fin 9) (c : PackedCoordinates) : PackedCoordinates :=
  Complex.I • packedContraction (univ : Finset SpinIndex) (fun s => (sg i s : ℂ)) (fun s => (s, (a + 1 : Fin 3))) (fun s => (tg i s, (a + 2 : Fin 3))) c

theorem two_theta {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (A B : V →L[ℂ] V) (v : V) :
    (((Real.sqrt 2 : ℝ) • A) * ((Real.sqrt 2 : ℝ) • B)) v = (2 : ℂ) • A (B v) := by
  change ((majoranaNormalization • A) * (majoranaNormalization • B)) v = _
  rw [mul_apply_eq_comp]
  simp only [_root_.smul_apply, map_smul, smul_smul, normalization_square]

attribute [local irreducible] pairedAlgebraData

/-- **Binding to the literal operator**, every colour and spatial label. -/
theorem packK_literal (a : Fin 3) (i : Fin 9) (c : PackedCoordinates) :
    originalTrialK pairedAlgebraData a i (packedCarrier c) = packedCarrier (packK a i c) := by
  unfold packK
  rw [map_smul, packedContraction_intertwines]
  unfold originalTrialK sourceContraction
  simp only [_root_.sum_apply, _root_.smul_apply, two_theta, pairedAlgebraData_theta]
  refine congrArg _ ?_
  rw [smul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single (tg i s)]
  · rw [γ_entry]; unfold e1; rw [ite_eq_left rfl, smul_comm]; push_cast; rfl
  · intro t _ h
    rw [γ_entry]; unfold e1; rw [ite_eq_right (Ne.symm h)]; simp
  · exact fun h => absurd (mem_univ _) h

/-- Exponent of the sign of the gamma row. -/
def sgx (i : Fin 9) (s : Fin 16) : ZMod 4 := if sg i s = 1 then 0 else 2
theorem sgx_ip (i : Fin 9) (s : Fin 16) : (sg i s : ℂ) = ip (sgx i s) := by
  have h : ∀ i s, sg i s = 1 ∨ sg i s = -1 := by decide
  unfold sgx
  rcases h i s with e | e
  · rw [ite_eq_left e, e, ip_zero]; norm_num
  · rw [ite_eq_right (by rw [e]; decide), e, ip_two]; norm_num

/-- Exponent of the term `s` of `K_{a,i}` on a mask with bits `b`. -/
def expo (a : Fin 3) (i : Fin 9) (s : Fin 16) (b : Fin 24 → ZMod 2) : ZMod 4 :=
  1 + sgx i s + ex1 (tg i s) (a + 2) b + ex1 s (a + 1) (flp b (md (tg i s) (a + 2)))

/-- **Columns of the literal contraction.** -/
theorem packK_column (a : Fin 3) (i : Fin 9) (m : Fin (2 ^ 24)) :
    packK a i (em m) = ∑ s : Fin 16, ip (expo a i s (bits m)) • em (xorMask (xorMask m (md (tg i s) (a + 2))) (md s (a + 1))) := by
  unfold packK packedContraction packedBilinear
  rw [smul_sum]
  refine sum_congr rfl fun s _ => ?_
  dsimp only
  rw [action_column, action_smul, action_column, bits_xor, smul_smul, smul_smul, smul_smul, sgx_ip, ← ip_one, ← ip_add, ← ip_add, ← ip_add]
  rfl

#print axioms packK_literal
#print axioms packK_column

end
end FCP.PackedColumns
