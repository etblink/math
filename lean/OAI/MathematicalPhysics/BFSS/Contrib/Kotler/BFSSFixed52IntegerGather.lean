import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52SparsePlane

/-! Exact integer coefficients and fourth-root phases for the literal packed action.
The rightmost operator acts first; the gather uses two XOR predecessors. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
noncomputable section
open OAI.BFSSQuantum FCP.BFSSS1V0
open FCP.BFSSMSYPackedCarrier FCP.BFSSMSYPackedMask
open scoped BigOperators

private theorem integerParity_cast (k : ℕ) :
    (((-1 : ℤ) ^ k : ℤ) : ℂ) = paritySign k := by
  induction k with
  | zero => simp [paritySign]
  | succ k ih =>
    rw [pow_succ, Int.cast_mul, ih, paritySign_succ]
    simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one]

/-- Integer sign on the exact finite bit count of the qualified decoder. -/
def packedIntegerSign (m : Fin (2 ^ 24)) (j : ℕ) : ℤ :=
  (-1) ^ popcountWidth 24 (m.val &&& (2 ^ j - 1))

theorem packedIntegerSign_cast (m : Fin (2 ^ 24)) (j : ℕ) :
    (packedIntegerSign m j : ℂ) = packedSign m j :=
  integerParity_cast _

#print axioms packedIntegerSign_cast

/-- Gather one input occupation and its integer sign times the original odd phase. -/
theorem packedMajorana_at (p : Source48Label) (c : PackedCoordinates)
    (m : Fin (2 ^ 24)) :
    packedMajorana p c m =
      c (xorMask m p.1) *
        ((packedIntegerSign (xorMask m p.1) (p.1.val + p.2.val) : ℂ) *
          Complex.I ^ p.2.val) := by
  by_cases h : p.2 = 0
  · rw [packedMajorana, ite_eq_left h]
    change c (xorMask m p.1) * packedSign (xorMask m p.1) p.1.val = _
    have hv : p.2.val = 0 := congrArg Fin.val h
    rw [hv, Nat.add_zero, pow_zero, mul_one, packedIntegerSign_cast]
  · rw [packedMajorana, ite_eq_right h]
    change c (xorMask m p.1) * (Complex.I * packedSign (xorMask m p.1) (p.1.val + 1)) = _
    have hv : p.2.val = 1 := by
      have hn : p.2.val ≠ 0 := fun e => h (Fin.ext e)
      have hb := p.2.isLt
      omega
    rw [hv, pow_one, packedIntegerSign_cast]
    rw [mul_comm Complex.I]

#print axioms packedMajorana_at

/-- Embed integer coordinates without modifying the packed carrier. -/
def integerPacked (f : Fin (2 ^ 24) → ℤ) : PackedCoordinates :=
  WithLp.toLp 2 (fun m => (f m : ℂ))

theorem integerPacked_at (f : Fin (2 ^ 24) → ℤ) (m : Fin (2 ^ 24)) :
    integerPacked f m = (f m : ℂ) := rfl

/-- All arithmetic before the common fourth-root phase is integral. -/
def packedPairInteger (f : Fin (2 ^ 24) → ℤ) (p q : Source48Label)
    (m : Fin (2 ^ 24)) : ℤ :=
  let mid := xorMask m p.1
  let prev := xorMask mid q.1
  f prev * packedIntegerSign prev (q.1.val + q.2.val) *
    packedIntegerSign mid (p.1.val + p.2.val)

theorem packedMajorana_pair_integer_at (f : Fin (2 ^ 24) → ℤ)
    (p q : Source48Label) (m : Fin (2 ^ 24)) :
    packedMajorana p (packedMajorana q (integerPacked f)) m =
      (packedPairInteger f p q m : ℂ) * Complex.I ^ (p.2.val + q.2.val) := by
  rw [packedMajorana_at, packedMajorana_at, integerPacked_at]
  simp only [packedPairInteger, Int.cast_mul, pow_add]
  ring

#print axioms packedMajorana_pair_integer_at

/-- Exact signed residual before the original common 1/8 factor. -/
def packedStarResidual (f : Fin (2 ^ 24) → ℤ) (i : SpaceIndex)
    (m : Fin (2 ^ 24)) : ℂ :=
  ∑ p : Source48Label,
    ((starRowSign i p * packedPairInteger f p (starPartner i p) m : ℤ) : ℂ) *
      Complex.I ^ (p.2.val + (starPartner i p).2.val)

private theorem coordinate_weighted_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℂ) (v : ι → EuclideanSpace ℂ κ) (m : κ) :
    (∑ p : ι, w p • v p) m = ∑ p : ι, w p * v p m := by
  let D : EuclideanSpace ℂ κ →ₗ[ℂ] ℂ :=
    PiLp.projₗ 2 (𝕜 := ℂ) (β := fun _ : κ => ℂ) m
  change D (∑ p : ι, w p • v p) = _
  rw [map_sum D]
  apply Finset.sum_congr rfl
  intro p _
  rw [map_smul D]
  rfl

private theorem weighted_integer (z k : ℤ) (u : ℂ) :
    (((z : ℝ) / 8 : ℝ) : ℂ) * ((k : ℂ) * u) =
      (1 / 8 : ℂ) * (((z * k : ℤ) : ℂ) * u) := by
  push_cast
  ring

/-- The sparse contraction at one coordinate equals the exact integer-phase residual / 8. -/
theorem packed_sparse_residual_at (f : Fin (2 ^ 24) → ℤ)
    (i : SpaceIndex) (m : Fin (2 ^ 24)) :
    (∑ p : Source48Label, (((starRowSign i p : ℝ) / 8 : ℝ) : ℂ) •
      packedMajorana p (packedMajorana (starPartner i p) (integerPacked f))) m =
      (1 / 8 : ℂ) * packedStarResidual f i m := by
  rw [coordinate_weighted_sum, packedStarResidual, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [packedMajorana_pair_integer_at]
  exact weighted_integer (starRowSign i p)
    (packedPairInteger f p (starPartner i p) m)
    (Complex.I ^ (p.2.val + (starPartner i p).2.val))

#print axioms packed_sparse_residual_at

end
end FCP.BFSSFixed52
