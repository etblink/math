import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52PackedSeed
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52PolynomialCores
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSMSYPackedBilinear
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSMSYPythonGammaRows

/-! Transport the frozen diagonal output coordinate through the packed Majoranas to the literal Yukawa operator. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSMSYPackedMask FCP.BFSSMSYPackedCarrier
open FCP.BFSSMSYPackedBilinear FCP.BFSSMSYPythonGammaRows FCP.BFSSMSYNormalizedToggle
open scoped BigOperators

def anchorMask : Fin (2 ^ 24) := ⟨41728, by decide⟩

private def firstSlot (s : SpinIndex) : Fin 24 :=
  ⟨firstColorBit s.val, by have h := s.isLt; unfold firstColorBit; omega⟩

private def secondSlot (s : SpinIndex) : Fin 24 :=
  ⟨secondColorBit s.val, by have h := s.isLt; unfold secondColorBit; omega⟩

private def anchorMiddle (s : SpinIndex) := xorMask anchorMask (firstSlot s)
private def anchorPredecessor (s : SpinIndex) := xorMask (anchorMiddle s) (secondSlot s)

private theorem firstSlot_eq (s : SpinIndex) :
    colorModeEquiv ((spinPairEquiv s).1, (1 : Fin 3)) = firstSlot s :=
  Fin.ext (by
    rw [packedMode_numeric]
    change 1 + 3 * (s.val / 2) = 3 * (s.val / 2) + 1
    exact Nat.add_comm _ _)

private theorem secondSlot_eq (s : SpinIndex) :
    colorModeEquiv ((spinPairEquiv s).1, (2 : Fin 3)) = secondSlot s :=
  Fin.ext (by
    rw [packedMode_numeric]
    change 2 + 3 * (s.val / 2) = 3 * (s.val / 2) + 2
    exact Nat.add_comm _ _)

private def parityAt (m : Fin (2 ^ 24)) (j : ℕ) : ℤ :=
  if (-1 : ℤˣ) ^ popcountWidth 24 (m.val &&& (2 ^ j - 1)) = 1 then 1 else -1

private theorem parityAt_cast (m : Fin (2 ^ 24)) (j : ℕ) :
    (parityAt m j : ℂ) = packedSign m j := by
  unfold parityAt packedSign paritySign
  split_ifs <;> norm_num

private theorem anchorFirstSign : ∀ s : SpinIndex,
    parityAt (anchorMiddle s) (firstColorBit s.val + s.val % 2) =
      lowSign (middleMask s.val 41728) (firstColorBit s.val + s.val % 2) := by decide

private theorem anchorSecondSign : ∀ s : SpinIndex,
    parityAt (anchorPredecessor s) (secondColorBit s.val + s.val % 2) =
      lowSign (predecessorMask s.val 41728) (secondColorBit s.val + s.val % 2) := by decide

private theorem selectedAction_coordinate (i : Fin 24) (k : Fin 2) (c : PackedCoordinates)
    (m : Fin (2 ^ 24)) :
    (if k = 0 then packedEvenAction i c else packedOddAction i c) m =
      c (xorMask m i) * (Complex.I ^ k.val * packedSign (xorMask m i) (i.val + k.val)) := by
  fin_cases k
  · change packedEvenAction i c m = c (xorMask m i) * (Complex.I ^ 0 *
      packedSign (xorMask m i) (i.val + 0))
    simp only [packedEvenAction, packedWeighted, packedEvenWeight, pow_zero, Nat.add_zero, one_mul]
  · change packedOddAction i c m = c (xorMask m i) * (Complex.I ^ 1 *
      packedSign (xorMask m i) (i.val + 1))
    simp only [packedOddAction, packedWeighted, packedOddWeight, pow_one]

private theorem apply_coordinate (s : SpinIndex) (a : ColorIndex 2)
    (c : PackedCoordinates) (m : Fin (2 ^ 24)) :
    let i := colorModeEquiv ((spinPairEquiv s).1, a)
    packedAction s a c m =
      c (xorMask m i) * (Complex.I ^ (s.val % 2) * packedSign (xorMask m i) (i.val + s.val % 2)) := by
  have h := selectedAction_coordinate (colorModeEquiv ((spinPairEquiv s).1, a))
    (spinPairEquiv s).2 c m
  rw [(spinPair_numeric s).2] at h
  exact h

private theorem packedTerm_at_anchor (c : PackedCoordinates)
    (hc : ∀ m : Fin (2 ^ 24), c m = (seedCoefficient m.val : ℂ)) (s : SpinIndex) :
    (axisEightSign s.val : ℂ) * packedBilinear (s, (1 : Fin 3)) (s, (2 : Fin 3)) c anchorMask =
      (diagonalSeedTerm s.val 41728 : ℂ) := by
  have h₁ := apply_coordinate s (1 : Fin 3) (packedAction s (2 : Fin 3) c) anchorMask
  have h₂ := apply_coordinate s (2 : Fin 3) c (anchorMiddle s)
  dsimp only at h₁ h₂
  rw [firstSlot_eq] at h₁
  rw [secondSlot_eq] at h₂
  change packedBilinear (s, (1 : Fin 3)) (s, (2 : Fin 3)) c anchorMask = _ at h₁
  rw [h₁]
  change (axisEightSign s.val : ℂ) *
    (packedAction s (2 : Fin 3) c (anchorMiddle s) *
      (Complex.I ^ (s.val % 2) * packedSign (anchorMiddle s)
        (firstColorBit s.val + s.val % 2))) = _
  rw [h₂]
  change (axisEightSign s.val : ℂ) *
    ((c (anchorPredecessor s) * (Complex.I ^ (s.val % 2) * packedSign (anchorPredecessor s)
      (secondColorBit s.val + s.val % 2))) *
      (Complex.I ^ (s.val % 2) * packedSign (anchorMiddle s)
        (firstColorBit s.val + s.val % 2))) = _
  rw [← parityAt_cast, ← parityAt_cast, anchorFirstSign, anchorSecondSign, hc]
  have hp : (anchorPredecessor s).val = predecessorMask s.val 41728 := rfl
  simp only [diagonalSeedTerm, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, hp]
  have phase : Complex.I ^ (s.val % 2) * Complex.I ^ (s.val % 2) =
      (-1 : ℂ) ^ (s.val % 2) := by rw [← mul_pow, Complex.I_mul_I]
  rw [← phase]
  ring

/-- Diagonal gamma contraction on axis eight and the cyclic color pair (1,2). -/
def packedAxisEight (c : PackedCoordinates) : PackedCoordinates :=
  packedContraction (Finset.univ : Finset SpinIndex) (fun s => (axisEightSign s.val : ℂ))
    (fun s => (s, (1 : Fin 3))) (fun s => (s, (2 : Fin 3))) c

theorem fixedSeed_packedAxisEight_readback (c : PackedCoordinates)
    (hc : ∀ m : Fin (2 ^ 24), c m = (seedCoefficient m.val : ℂ)) :
    packedAxisEight c anchorMask = (-84 : ℂ) := by
  let ev : PackedCoordinates →ₗ[ℂ] ℂ := (EuclideanSpace.proj anchorMask).toLinearMap
  change ev (packedAxisEight c) = _
  unfold packedAxisEight packedContraction
  rw [map_sum]
  calc
    _ = ∑ s : SpinIndex, (diagonalSeedTerm s.val 41728 : ℂ) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [map_smul, smul_eq_mul]
      exact packedTerm_at_anchor c hc s
    _ = _ := by
      rw [← Int.cast_sum, fixedSeed_diagonalAnchor]
      norm_num

private theorem gamma_target_eight : ∀ s : SpinIndex, pythonRowTarget (8 : SpaceIndex) s = s := by
  decide

private theorem gamma_sign_eight : ∀ s : SpinIndex, pythonRowSign (8 : SpaceIndex) s = axisEightSign s.val := by
  decide

attribute [local irreducible] pairedAlgebraData

private theorem gamma_eight (s t : SpinIndex) :
    (pairedAlgebraData.gamma 8 s t : ℂ) =
      if s = t then (axisEightSign s.val : ℂ) else 0 := by
  rw [sourceGamma_entry, gamma_target_eight, gamma_sign_eight]
  split_ifs <;> simp

private theorem normalizedComposition {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A B : V →L[ℂ] V) (v : V) :
    (((Real.sqrt 2 : ℝ) • A) * ((Real.sqrt 2 : ℝ) • B)) v =
      (2 : ℂ) • A (B v) := by
  change ((majoranaNormalization • A) * (majoranaNormalization • B)) v = _
  rw [mul_apply_eq_comp]
  simp only [_root_.smul_apply, map_smul, smul_smul, normalization_square]

/-- The actual cyclic Majorana coefficient at axis eight is the transported packed contraction. -/
theorem packedAxisEight_original (c : PackedCoordinates) :
    originalTrialK pairedAlgebraData 0 8 (packedCarrier c) =
      Complex.I • packedCarrier (packedAxisEight c) := by
  rw [packedAxisEight, packedContraction_intertwines]
  unfold originalTrialK sourceContraction
  have colorFirst : (0 : TrialColor) + 1 = 1 := by decide
  have colorSecond : (0 : TrialColor) + 2 = 2 := by decide
  simp only [colorFirst, colorSecond, _root_.sum_apply, _root_.smul_apply,
    gamma_eight, normalizedComposition, pairedAlgebraData_theta]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_eq_single s]
  · simp only [ite_true, smul_comm (axisEightSign s.val : ℂ) (2 : ℂ)]
  · intro t _ h
    simp [h.symm]
  · simp

/-- Unit bosonic configuration with only axis eight, color zero active. -/
def anchorRay : Boson 2 :=
  EuclideanSpace.single ((8 : SpaceIndex), (0 : TrialColor)) 1

theorem coreY_anchorRay (M : AlgebraData 2) (v : Fermion 2) :
    coreY (fun a i => (originalTrialK M a i).restrictScalars ℝ)
        (trialCoordinates anchorRay) v =
      (1 / Real.sqrt 2 : ℝ) • originalTrialK M 0 8 v := by
  have coord (i : SpaceIndex) (a : TrialColor) :
      trialCoordinates anchorRay i a = if i = 8 ∧ a = 0 then 1 else 0 := by
    simp only [trialCoordinates, anchorRay, EuclideanSpace.single, PiLp.single_apply, Prod.mk.injEq]
  have hz : coreZ (fun a i => (originalTrialK M a i).restrictScalars ℝ)
      (trialCoordinates anchorRay) = (originalTrialK M 0 8).restrictScalars ℝ := by
    unfold coreZ
    rw [Finset.sum_eq_single (0 : TrialColor)]
    · rw [Finset.sum_eq_single (8 : SpaceIndex)]
      · simp [coord]
      · intro i _ hi
        simp [coord, hi]
      · simp
    · intro a _ ha
      simp [coord, ha]
    · simp
  rw [coreY, hz]
  rfl

#print axioms fixedSeed_packedAxisEight_readback
#print axioms packedAxisEight_original
#print axioms coreY_anchorRay

end
end FCP.BFSSFixed52
