import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52PackedPlane
import NativeCompute

/-! LOCAL CANDIDATE (not staged, not qualified). Computable phases of Lean's packed Majorana pairs.

`packedMajorana p (packedMajorana q x)` at an output state `m` is `i^e · x(m ⊕ e_p ⊕ e_q)`, where the exponent
`e = phaseExp p q m` is computed from the prefix parities of `m` alone (`P_j(m)` = parity of the bits of `m`
below `j`), using `P_j(m ⊕ 2^k) = P_j(m) xor [k < j]`. `prefMask m` stores all 25 prefix parities in one
natural number, so the kernel evaluates each phase with a few bit operations. -/
set_option autoImplicit false

namespace FCP.NativePhase
open OAI.BFSSQuantum FCP.BFSSMSYPackedCarrier FCP.BFSSMSYPackedMask FCP.BFSSFixed52
open FCP.BFSSS1V0 FCP.NativeCompute

theorem paritySign_zero : paritySign 0 = 1 := by simp [paritySign]

theorem popcountWidth_zero : popcountWidth 24 0 = 0 := by
  simp [popcountWidth, decodeNat]

/-- The library's popcount sign is the prefix parity. -/
theorem paritySign_prefPar (u : Fin (2 ^ 24)) : ∀ j, j ≤ 24 →
    paritySign (popcountWidth 24 (u.val &&& (2 ^ j - 1))) = if prefPar u.val j then -1 else 1
  | 0, _ => by simp [prefPar, popcountWidth_zero, paritySign_zero]
  | j + 1, hj => by
    have ih := paritySign_prefPar u j (by omega)
    have hc := packedCount_succ u ⟨j, by omega⟩
    simp only at hc
    rw [hc]
    have hmem : (⟨j, by omega⟩ : Fin 24) ∈ decodeMask u ↔ u.val.testBit j = true :=
      mem_decodeMask u ⟨j, by omega⟩
    by_cases hb : u.val.testBit j = true
    · rw [ite_eq_left (hmem.mpr hb), paritySign_succ, ih]
      simp only [prefPar, hb]
      cases prefPar u.val j <;> simp
    · have hb' : u.val.testBit j = false := by simpa using hb
      rw [ite_eq_right (fun h => hb (hmem.mp h)), Nat.add_zero, ih]
      simp only [prefPar, hb']
      cases prefPar u.val j <;> simp

noncomputable def iPow (e : ℕ) : ℂ := Complex.I ^ (e % 4)

/-- The library weight of a packed Majorana label at an input state. -/
noncomputable def wt (p : Source48Label) (u : Fin (2 ^ 24)) : ℂ :=
  if p.2 = 0 then packedEvenWeight p.1 u else packedOddWeight p.1 u

theorem packedMajorana_apply (p : Source48Label) (y : PackedCoordinates) (m : Fin (2 ^ 24)) :
    packedMajorana p y m = y (xorMask m p.1) * wt p (xorMask m p.1) := by
  unfold packedMajorana wt
  split_ifs <;> rfl

theorem sign_of (b : Bool) : (if b then (-1 : ℂ) else 1) = Complex.I ^ (2 * b2n b) := by
  cases b <;> simp [b2n, Complex.I_sq]

theorem wt_prefPar (p : Source48Label) (u : Fin (2 ^ 24)) :
    wt p u = Complex.I ^ (p.2.val + 2 * b2n (prefPar u.val (p.1.val + p.2.val))) := by
  have h2 := p.2.isLt
  unfold wt
  by_cases hs : p.2 = 0
  · rw [ite_eq_left hs, packedEvenWeight, packedSign, paritySign_prefPar u p.1.val (by omega), sign_of]
    rw [hs]; simp
  · have hs1 : p.2.val = 1 := by
      have : p.2.val ≠ 0 := fun h => hs (Fin.ext h)
      omega
    rw [ite_eq_right hs, packedOddWeight, packedSign, paritySign_prefPar u (p.1.val + 1) (by omega),
      sign_of, hs1, pow_add, pow_one]

theorem I_pow_mod (e : ℕ) : Complex.I ^ e = Complex.I ^ (e % 4) := by
  have h4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
  conv_lhs => rw [← Nat.div_add_mod e 4]
  rw [pow_add, pow_mul, h4, one_pow, one_mul]

theorem iPow_add (a b : ℕ) : iPow (a + b) = iPow a * iPow b := by
  unfold iPow
  rw [← I_pow_mod, ← I_pow_mod, ← I_pow_mod, pow_add]

theorem I_pow_eq_iPow (e : ℕ) : Complex.I ^ e = iPow e := by
  rw [iPow, I_pow_mod]

theorem iPow_mod (e : ℕ) : iPow (e % 4) = iPow e := by simp [iPow]

/-- Pair evaluation: `θ_p θ_q x` at `m` is a Gaussian unit times the input coordinate. -/
theorem pair_apply (p q : Source48Label) (x : PackedCoordinates) (m : Fin (2 ^ 24)) :
    packedMajorana p (packedMajorana q x) m =
      iPow (phaseExp (prefMask m.val) p.1.val p.2.val q.1.val q.2.val) *
        x (xorMask (xorMask m p.1) q.1) := by
  rw [packedMajorana_apply, packedMajorana_apply, wt_prefPar, wt_prefPar]
  -- prefix parities of the two intermediate states, from those of `m`
  have hp2 := p.2.isLt; have hq2 := q.2.isLt; have hp1 := p.1.isLt; have hq1 := q.1.isLt
  have e1 : (xorMask m p.1).val = m.val ^^^ 2 ^ p.1.val := rfl
  have e2 : (xorMask (xorMask m p.1) q.1).val = (m.val ^^^ 2 ^ p.1.val) ^^^ 2 ^ q.1.val := rfl
  rw [e1, e2, prefPar_xor, prefPar_xor, prefPar_xor,
    ← prefMask_spec m.val _ (by omega), ← prefMask_spec m.val _ (by omega)]
  simp only [I_pow_eq_iPow, phaseExp]
  rw [iPow_mod, mul_assoc, mul_comm, ← iPow_add]
  congr 2
  omega

#print axioms paritySign_prefPar
#print axioms prefMask_spec
#print axioms pair_apply

end FCP.NativePhase
