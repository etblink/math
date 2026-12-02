import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD41RegulatedCutoffCorrection

/-! Estimate the literal regulated four-plane generator form on the original smooth core. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD42
noncomputable section
open MeasureTheory
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyX0OriginalXiNormAndCutoff
open FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD37 FCP.BFSSP3AuxHardyG18HBD38
open FCP.BFSSP3AuxHardyG18HBD39 FCP.BFSSP3AuxHardyG18HBD40 FCP.BFSSP3AuxHardyG18HBD41
open scoped BigOperators

/-- The generator summand of the exact G18HBD38 regulated anticommutator. -/
def originalRegulatedGeneratorValue (M : AlgebraData 2) (ε : ℝ)
    (f : SmoothCore 2) (x : Boson 2) : Fermion 2 :=
  (regulatedHardyWeight ε x : ℂ) • originalFourPlaneGeneratorValue M f x

private theorem generator_inner_integrable (M : AlgebraData 2) {ε : ℝ}
    (hε : 0 < ε) (f : SmoothCore 2) :
    Integrable (fun x : Boson 2 => inner ℂ (f x) (originalRegulatedGeneratorValue M ε f x)) := by
  let g : SmoothCore 2 :=
    realCutoff (regulatedHardyWeight ε) (regulatedHardyWeight_contDiff hε)
      (∑ a : SpinIndex, (M.charge a (originalFourPlaneTauCore M a f) +
        originalFourPlaneTauCore M a (M.charge a f)))
  have hg (x : Boson 2) : g x = originalRegulatedGeneratorValue M ε f x := by
    change (regulatedHardyWeight ε x : ℂ) •
      (∑ a : SpinIndex, (M.charge a (originalFourPlaneTauCore M a f) +
        originalFourPlaneTauCore M a (M.charge a f))) x =
        (regulatedHardyWeight ε x : ℂ) • originalFourPlaneGeneratorValue M f x
    simp only [_root_.sum_apply, IsAddApply.add_apply]
    exact congrArg (fun v : Fermion 2 => (regulatedHardyWeight ε x : ℂ) • v)
      (originalFourPlaneTauCore_anticommutator M f x)
  exact (coreInner_integrable f g).congr
    (Filter.Eventually.of_forall (fun x => congrArg (inner ℂ (f x)) (hg x)))

private theorem weightedTau_eval (M : AlgebraData 2) {ε : ℝ} (hε : 0 < ε)
    (a : SpinIndex) (f : SmoothCore 2) (x : Boson 2) :
    originalRegulatedWeightedTau M hε a f x =
      (regulatedHardyWeight ε x : ℂ) • originalFourPlaneTauCore M a f x := rfl

private theorem correction_inner_integrable (M : AlgebraData 2) {ε : ℝ}
    (hε : 0 < ε) (f : SmoothCore 2) :
    Integrable (fun x : Boson 2 => inner ℂ (f x) (originalRegulatedCutoffCorrectionValue M ε f x)) := by
  let p : SpinIndex → SmoothCore 2 := fun a =>
    originalRegulatedWeightedXi M hε a (originalRegulatedWeightedTau M hε a f)
  let c : SmoothCore 2 := ((2 : ℂ) * Complex.I) • ∑ a : SpinIndex, p a
  have hc (x : Boson 2) : c x = originalRegulatedCutoffCorrectionValue M ε f x := by
    have hp (a : SpinIndex) :
        p a x = (regulatedHardyWeight ε x : ℂ) ^ 2 •
          originalHardyXi M a x (originalFourPlaneTauCore M a f x) := by
      change originalRegulatedWeightedXi M hε a (originalRegulatedWeightedTau M hε a f) x = _
      rw [originalRegulatedWeightedXi_apply, weightedTau_eval, map_smul, smul_smul, pow_two]
    simp only [c, IsSMulApply.smul_apply, _root_.sum_apply, hp, ← Finset.smul_sum, smul_smul,
      originalRegulatedCutoffCorrectionValue]
  exact (coreInner_integrable f c).congr
    (Filter.Eventually.of_forall (fun x => congrArg (inner ℂ (f x)) (hc x)))

/-- Split the exact complex weighted anticommutator integral into its two integrable terms. -/
theorem originalRegulatedAnticommutator_integral_split (M : AlgebraData 2) {ε : ℝ}
    (hε : 0 < ε) (f : SmoothCore 2) :
    (∫ x : Boson 2, inner ℂ (f x) (originalRegulatedAnticommutatorValue M ε f x)) =
      (∫ x : Boson 2, inner ℂ (f x) (originalRegulatedGeneratorValue M ε f x)) +
      ∫ x : Boson 2, inner ℂ (f x) (originalRegulatedCutoffCorrectionValue M ε f x) := by
  calc
    _ = ∫ x : Boson 2, (inner ℂ (f x) (originalRegulatedGeneratorValue M ε f x) +
        inner ℂ (f x) (originalRegulatedCutoffCorrectionValue M ε f x)) := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [originalRegulatedAnticommutatorValue, originalRegulatedGeneratorValue,
        originalRegulatedCutoffCorrectionValue, inner_add_right]
    _ = _ := integral_add (generator_inner_integrable M hε f) (correction_inner_integrable M hε f)

#print axioms originalRegulatedAnticommutator_integral_split

/-- The mixed charge–tau and cutoff bounds control the real regulated generator form. -/
theorem originalRegulatedGenerator_integral_re_le (M : AlgebraData 2) {ε : ℝ}
    (hε : 0 < ε) (f : SmoothCore 2) (hiso : OriginalRegulatedNinthAxisMoment ε f) :
    (∫ x : Boson 2, inner ℂ (f x) (originalRegulatedGeneratorValue M ε f x)).re ≤
      8 * Real.sqrt (M.coreForm f * ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 / 28) +
      2 * Real.sqrt (8 / 28 : ℝ) * ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 := by
  let g : ℂ := ∫ x : Boson 2, inner ℂ (f x) (originalRegulatedGeneratorValue M ε f x)
  let c : ℂ := ∫ x : Boson 2, inner ℂ (f x) (originalRegulatedCutoffCorrectionValue M ε f x)
  let A : ℝ := ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2
  let B : ℝ := 8 * Real.sqrt (M.coreForm f * A / 28)
  let D : ℝ := 2 * Real.sqrt (8 / 28 : ℝ) * A
  have hsum : g.re + c.re ≤ B := by
    have h := originalRegulatedWeightedAnticommutator_diagonal_re M hε f
    rw [originalRegulatedAnticommutator_integral_split M hε f, Complex.add_re] at h
    exact h.le.trans (originalRegulatedMixedChargeTau_le M hε f hiso)
  have hc : |c.re| ≤ D := originalRegulatedCutoffCorrection_integral_abs_re_le M hε f hiso
  change g.re ≤ B + D
  calc
    g.re ≤ B - c.re := le_sub_iff_add_le.mpr hsum
    _ = B + -c.re := sub_eq_add_neg _ _
    _ ≤ B + D := add_le_add (le_refl B) ((neg_le_abs _).trans hc)

#print axioms originalRegulatedGenerator_integral_re_le
end
end FCP.BFSSP3AuxHardyG18HBD42
