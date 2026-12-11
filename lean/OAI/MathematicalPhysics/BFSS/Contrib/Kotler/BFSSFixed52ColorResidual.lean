import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ByteParity
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSMSYPackedColor

/-! Original packed gauge contraction and a reusable integer template residual. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
noncomputable section
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A
open FCP.BFSSMSYPackedCarrier FCP.BFSSMSYPackedBilinear
open FCP.BFSSMSYPackedColor FCP.BFSSMSYPackedMask FCP.BFSSMSYNormalizedToggle
open scoped BigOperators

theorem packedAction_eq_arithmeticMajorana (s : SpinIndex) (a : ColorIndex 2)
    (x : PackedCoordinates) :
    packedAction s a x = packedMajorana (arithmeticLabel s a) x := by
  rw [← arithmetic_paired_label]
  obtain ⟨⟨j, rho⟩, rfl⟩ := spinPairEquiv.symm.surjective s
  rw [packedAction, Equiv.apply_symm_apply]
  by_cases h : rho = 0
  · subst rho
    rw [pairedLabel_even] <;> rfl
  · have hr : rho = 1 := by
      apply Fin.ext
      have hn : rho.val ≠ 0 := fun he => h (Fin.ext he)
      have hb := rho.isLt
      omega
    subst rho
    rw [pairedLabel_odd] <;> rfl

#print axioms packedAction_eq_arithmeticMajorana

def colorPhaseSign (s : SpinIndex) : ℤ :=
  if s.val % 2 = 0 then 1 else -1

private theorem colorPhase_cast (s : SpinIndex) :
    Complex.I ^ ((arithmeticLabel s 0).2.val + (arithmeticLabel s 0).2.val) =
      (colorPhaseSign s : ℂ) := by
  fin_cases s <;> norm_num [arithmeticLabel, colorPhaseSign, Complex.I_sq]

def colorIntegerResidual (f : Occupation → ℤ) (a b : ColorIndex 2)
    (m : Occupation) : ℤ :=
  ∑ s : SpinIndex, colorPhaseSign s *
    packedPairInteger f (arithmeticLabel s a) (arithmeticLabel s b) m

theorem packedColorPlane_integer_at (f : Occupation → ℤ) (a b : ColorIndex 2)
    (m : Occupation) :
    packedColorPlane a b (integerPacked f) m = (colorIntegerResidual f a b m : ℂ) := by
  let D : PackedCoordinates →ₗ[ℂ] ℂ :=
    PiLp.projₗ 2 (𝕜 := ℂ) (β := fun _ : Occupation => ℂ) m
  change D (packedColorPlane a b (integerPacked f)) = _
  simp only [packedColorPlane, packedContraction, one_smul, map_sum D,
    colorIntegerResidual, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro s _
  change packedAction s a (packedAction s b (integerPacked f)) m =
    (↑(colorPhaseSign s * packedPairInteger f (arithmeticLabel s a)
      (arithmeticLabel s b) m) : ℂ)
  rw [packedAction_eq_arithmeticMajorana, packedAction_eq_arithmeticMajorana,
    packedMajorana_pair_integer_at, Int.cast_mul]
  have hp : (arithmeticLabel s a).2.val + (arithmeticLabel s b).2.val =
      (arithmeticLabel s 0).2.val + (arithmeticLabel s 0).2.val := rfl
  rw [hp, colorPhase_cast, mul_comm]

#print axioms packedColorPlane_integer_at

def colorPairByte (f : Occupation → ℤ) (p q : Source48Label) (m : Occupation) : ℤ :=
  let mid := xorMask m p.1
  let prev := xorMask mid q.1
  f prev * byteSign prev (q.1.val + q.2.val) * byteSign mid (p.1.val + p.2.val)

theorem colorPairByte_eq (f : Occupation → ℤ) (p q : Source48Label) (m : Occupation) :
    colorPairByte f p q m = packedPairInteger f p q m := by
  unfold colorPairByte packedPairInteger
  simp only [byteSign_eq, compactSign, packedIntegerSign, recursivePopcount_eq]

#print axioms colorPairByte_eq

def colorByteResidual (f : Occupation → ℤ) (a b : ColorIndex 2)
    (m : Occupation) : ℤ :=
  ∑ s : SpinIndex, colorPhaseSign s *
    colorPairByte f (arithmeticLabel s a) (arithmeticLabel s b) m

theorem colorByteResidual_eq (f : Occupation → ℤ) (a b : ColorIndex 2) (m : Occupation) :
    colorByteResidual f a b m = colorIntegerResidual f a b m := by
  simp only [colorByteResidual, colorIntegerResidual, colorPairByte_eq]

#print axioms colorByteResidual_eq

def templateResidual {k : ℕ} (v : Fin (2 ^ k) → ℤ) (m : Fin (2 ^ k)) : ℤ :=
  ∑ j : Fin k, (if m.val.testBit j.val then -1 else 1) * v (xorMask m j)

theorem templateResidual_scale {k : ℕ} (c : ℤ) (v : Fin (2 ^ k) → ℤ)
    (m : Fin (2 ^ k)) :
    templateResidual (fun j => c * v j) m = c * templateResidual v m := by
  unfold templateResidual
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

#print axioms templateResidual_scale

end
end FCP.BFSSFixed52
