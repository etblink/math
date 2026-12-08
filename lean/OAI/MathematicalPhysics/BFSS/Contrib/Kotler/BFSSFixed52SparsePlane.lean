import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52PackedPlane
import Batteries.Tactic.OpenPrivate

/-! Exact signed-permutation row reduction of the original star-plane bivector. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
noncomputable section
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A
open FCP.BFSSSU2Full FCP.BFSSGamma9
open FCP.BFSSP3AuxHardyG18G FCP.BFSSMSYPackedCarrier
open scoped BigOperators Matrix

open private gammaInt in gamma
open private perm sign in gammaInt

/-- The unique original spin partner in a row of gamma_i gamma_8. -/
def starPartnerSpin (i : SpaceIndex) (a : SpinIndex) : SpinIndex :=
  perm i a

/-- Integer coefficient in that row, before the generator's factor one half. -/
def starSpinSign (i : SpaceIndex) (a : SpinIndex) : ℤ :=
  sign i a * sign 8 (perm i a)

private theorem axisEight_perm : ∀ a : SpinIndex, perm 8 a = a := by
  decide

private theorem gamma_product_entry (i : SpaceIndex) (a b : SpinIndex) :
    (gamma i * gamma 8) a b =
      if starPartnerSpin i a = b then (starSpinSign i a : ℝ) else 0 := by
  change (∑ k : SpinIndex,
    ((if perm i a = k then sign i a else 0 : ℤ) : ℝ) *
      ((if perm 8 k = b then sign 8 k else 0 : ℤ) : ℝ)) = _
  rw [Finset.sum_eq_single_of_mem (perm i a) (Finset.mem_univ _)]
  · rw [if_pos rfl, axisEight_perm]
    by_cases h : perm i a = b
    · simp only [starPartnerSpin, starSpinSign, if_pos h, Int.cast_mul]
    · simp only [starPartnerSpin, if_neg h, Int.cast_zero, mul_zero]
  · intro k _ hk
    simp only [Ne.symm hk, ite_false, Int.cast_zero, zero_mul]

attribute [local irreducible] pairedAlgebraData concreteAlgebraData

/-- The source spin generator uses the same row partner and literal half factor. -/
theorem original_star_spin_entry (i : SpaceIndex) (hi : i ≠ 8) (a b : SpinIndex) :
    pairedAlgebraData.sourceSpinPlaneGenerator i 8 a b =
      if starPartnerSpin i a = b then (starSpinSign i a : ℝ) / 2 else 0 := by
  rw [AlgebraData.sourceSpinPlaneGenerator, pairedAlgebraData.sourceGammaTwo_eq_mul i 8 hi,
    pairedAlgebraData_gamma, pairedAlgebraData_gamma,
    concreteAlgebraData_gamma, concreteAlgebraData_gamma]
  simp only [Matrix.smul_apply, smul_eq_mul, gamma_product_entry]
  split <;> ring

#print axioms original_star_spin_entry

/-- Lift the spin partner through the actual original color-preserving labeling. -/
def starPartner (i : SpaceIndex) (p : Source48Label) : Source48Label :=
  let ac := pairedLabelEquiv.symm p
  pairedLabelEquiv (starPartnerSpin i ac.1, ac.2)

def starRowSign (i : SpaceIndex) (p : Source48Label) : ℤ :=
  starSpinSign i (pairedLabelEquiv.symm p).1

theorem starPartner_paired (i : SpaceIndex) (a : SpinIndex) (A : ColorIndex 2) :
    starPartner i (pairedLabelEquiv (a, A)) =
      pairedLabelEquiv (starPartnerSpin i a, A) := by
  simp only [starPartner, Equiv.symm_apply_apply]

#print axioms starPartner_paired

theorem original_star_plane_row (i : SpaceIndex) (hi : i ≠ 8) (p q : Source48Label) :
    planeMatrix pairedAlgebraData i p q =
      if q = starPartner i p then (starRowSign i p : ℝ) / 2 else 0 := by
  obtain ⟨⟨a, A⟩, rfl⟩ := pairedLabelEquiv.surjective p
  obtain ⟨⟨b, B⟩, rfl⟩ := pairedLabelEquiv.surjective q
  rw [planeMatrix_paired_entry, original_star_spin_entry i hi, starPartner_paired]
  simp only [starRowSign, Equiv.symm_apply_apply]
  have he : pairedLabelEquiv (b, B) = pairedLabelEquiv (starPartnerSpin i a, A) ↔
      starPartnerSpin i a = b ∧ A = B := by
    constructor
    · intro h
      have e := pairedLabelEquiv.injective h
      exact ⟨(congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩
    · rintro ⟨hab, hAB⟩
      rw [hab, hAB]
  rw [he]
  by_cases hAB : A = B
  · rw [if_pos hAB]
    by_cases hab : starPartnerSpin i a = b
    · rw [if_pos hab, if_pos (And.intro hab hAB)]
    · rw [if_neg hab, if_neg (fun h => hab h.1)]
  · rw [if_neg hAB, if_neg (fun h => hAB h.2)]

#print axioms original_star_plane_row

private theorem one_partner_sum {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module ℂ V] (p : ι) (z : ℝ) (f : ι → V) :
    (∑ q : ι, (((if q = p then z / 2 else 0 : ℝ) / 4 : ℝ) : ℂ) • f q) =
      ((z / 8 : ℝ) : ℂ) • f p := by
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
  · rw [if_pos rfl]
    have h : z / 2 / 4 = z / 8 := by ring
    rw [h]
  · intro q _ hq
    simp only [hq, ite_false, zero_div, Complex.ofReal_zero, zero_smul]

/-- The full original 48 by 48 sum reduces to precisely one partner per row. -/
theorem packed_star_plane_sparse (i : SpaceIndex) (hi : i ≠ 8) (c : PackedCoordinates) :
    packedBivectorAction (planeMatrix pairedAlgebraData i) c =
      ∑ p : Source48Label, (((starRowSign i p : ℝ) / 8 : ℝ) : ℂ) •
        packedMajorana p (packedMajorana (starPartner i p) c) := by
  unfold packedBivectorAction
  apply Finset.sum_congr rfl
  intro p _
  simp only [original_star_plane_row i hi]
  exact one_partner_sum (starPartner i p) (starRowSign i p : ℝ)
    (fun q => packedMajorana p (packedMajorana q c))

#print axioms packed_star_plane_sparse

end
end FCP.BFSSFixed52
