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

#check originalRegulatedGeneratorValue

private theorem coreSum_add_apply (p q : SpinIndex → SmoothCore 2) (x : Boson 2) :
    (∑ a : SpinIndex, (p a + q a)) x =
      ∑ a : SpinIndex, (p a x + q a x) := by
  simp only [_root_.sum_apply, IsAddApply.add_apply]

#check coreSum_add_apply

private theorem generator_inner_integrable (M : AlgebraData 2) {ε : ℝ}
    (hε : 0 < ε) (f : SmoothCore 2) :
    Integrable (fun x : Boson 2 => inner ℂ (f x) (originalRegulatedGeneratorValue M ε f x)) := by
  let p : SpinIndex → SmoothCore 2 := fun a => M.charge a (originalFourPlaneTauCore M a f)
  let q : SpinIndex → SmoothCore 2 := fun a => originalFourPlaneTauCore M a (M.charge a f)
  let g : SmoothCore 2 :=
    realCutoff (regulatedHardyWeight ε) (regulatedHardyWeight_contDiff hε)
      (∑ a : SpinIndex, (p a + q a))
  have hg (x : Boson 2) : g x = originalRegulatedGeneratorValue M ε f x := by
    change (regulatedHardyWeight ε x : ℂ) • (∑ a : SpinIndex, (p a + q a)) x =
      (regulatedHardyWeight ε x : ℂ) • originalFourPlaneGeneratorValue M f x
    have hvalue : (∑ a : SpinIndex, (p a x + q a x)) =
        originalFourPlaneGeneratorValue M f x :=
      originalFourPlaneTauCore_anticommutator M f x
    exact congrArg (fun v : Fermion 2 => (regulatedHardyWeight ε x : ℂ) • v)
      ((coreSum_add_apply p q x).trans hvalue)
  exact (coreInner_integrable f g).congr
    (Filter.Eventually.of_forall (fun x => congrArg (inner ℂ (f x)) (hg x)))

#check generator_inner_integrable

private theorem weightedTau_eval (M : AlgebraData 2) {ε : ℝ} (hε : 0 < ε)
    (a : SpinIndex) (f : SmoothCore 2) (x : Boson 2) :
    originalRegulatedWeightedTau M hε a f x =
      (regulatedHardyWeight ε x : ℂ) • originalFourPlaneTauCore M a f x := rfl

#check weightedTau_eval

private theorem scaledCoreSum_apply (p : SpinIndex → SmoothCore 2)
    (x : Boson 2) (r s : ℂ) (v : SpinIndex → Fermion 2)
    (hp : ∀ a, p a x = s • v a) :
    (r • ∑ a : SpinIndex, p a) x = (r * s) • ∑ a : SpinIndex, v a := by
  calc
    _ = r • ∑ a : SpinIndex, p a x := by
      simp only [IsSMulApply.smul_apply, _root_.sum_apply]
    _ = r • ∑ a : SpinIndex, s • v a :=
      congrArg (fun z : Fermion 2 => r • z) (Finset.sum_congr rfl (fun a _ => hp a))
    _ = _ := by rw [← Finset.smul_sum, smul_smul]

#check scaledCoreSum_apply

private theorem correction_inner_integrable (M : AlgebraData 2) {ε : ℝ}
    (hε : 0 < ε) (f : SmoothCore 2) :
    Integrable (fun x : Boson 2 => inner ℂ (f x) (originalRegulatedCutoffCorrectionValue M ε f x)) := by
  let p : SpinIndex → SmoothCore 2 := fun a =>
    originalRegulatedWeightedXi M hε a (originalRegulatedWeightedTau M hε a f)
  let c : SmoothCore 2 := ((2 : ℂ) * Complex.I) • ∑ a : SpinIndex, p a
  have hc (x : Boson 2) : c x = originalRegulatedCutoffCorrectionValue M ε f x := by
    let v : SpinIndex → Fermion 2 := fun a =>
      originalHardyXi M a x (originalFourPlaneTauCore M a f x)
    have hp (a : SpinIndex) : p a x = (regulatedHardyWeight ε x : ℂ) ^ 2 • v a := by
      change originalRegulatedWeightedXi M hε a (originalRegulatedWeightedTau M hε a f) x =
        (regulatedHardyWeight ε x : ℂ) ^ 2 •
          originalHardyXi M a x (originalFourPlaneTauCore M a f x)
      rw [originalRegulatedWeightedXi_apply, weightedTau_eval, map_smul, smul_smul, pow_two]
    exact scaledCoreSum_apply p x ((2 : ℂ) * Complex.I)
      ((regulatedHardyWeight ε x : ℂ) ^ 2) v hp
  exact (coreInner_integrable f c).congr
    (Filter.Eventually.of_forall (fun x => congrArg (inner ℂ (f x)) (hc x)))

#check correction_inner_integrable

private theorem anticommutator_value_split (M : AlgebraData 2) (ε : ℝ)
    (f : SmoothCore 2) (x : Boson 2) :
    originalRegulatedAnticommutatorValue M ε f x =
      originalRegulatedGeneratorValue M ε f x + originalRegulatedCutoffCorrectionValue M ε f x := by
  unfold originalRegulatedAnticommutatorValue originalRegulatedGeneratorValue
    originalRegulatedCutoffCorrectionValue
  rfl

#check anticommutator_value_split

private theorem anticommutator_inner_split (M : AlgebraData 2) (ε : ℝ)
    (f : SmoothCore 2) (x : Boson 2) :
    inner ℂ (f x) (originalRegulatedAnticommutatorValue M ε f x) =
      inner ℂ (f x) (originalRegulatedGeneratorValue M ε f x) +
        inner ℂ (f x) (originalRegulatedCutoffCorrectionValue M ε f x) :=
  (congrArg (fun z : Fermion 2 => inner ℂ (f x) z) (anticommutator_value_split M ε f x)).trans
    (inner_add_right (𝕜 := ℂ) (f x) (originalRegulatedGeneratorValue M ε f x)
      (originalRegulatedCutoffCorrectionValue M ε f x))

#check anticommutator_inner_split

private theorem integral_scalar_split (u v w : Boson 2 → ℂ)
    (hs : ∀ x, u x = v x + w x)
    (hv : Integrable v) (hw : Integrable w) :
    (∫ x, u x) = (∫ x, v x) + ∫ x, w x := by
  have h : (∫ x, u x) = ∫ x, (v x + w x) :=
    integral_congr_ae (μ := (volume : Measure (Boson 2))) (Filter.Eventually.of_forall hs)
  exact h.trans (integral_add (μ := (volume : Measure (Boson 2))) (f := v) (g := w) hv hw)

#check integral_scalar_split

private def corePairIntegral (f : SmoothCore 2) (v : Boson 2 → Fermion 2) : ℂ :=
  ∫ x : Boson 2, inner ℂ (f x) (v x)

#check corePairIntegral

private theorem corePairIntegral_split (f : SmoothCore 2) (u v w : Boson 2 → Fermion 2)
    (hs : ∀ x : Boson 2, inner ℂ (f x) (u x) = inner ℂ (f x) (v x) + inner ℂ (f x) (w x))
    (hv : Integrable (fun x : Boson 2 => inner ℂ (f x) (v x)))
    (hw : Integrable (fun x : Boson 2 => inner ℂ (f x) (w x))) :
    corePairIntegral f u = corePairIntegral f v + corePairIntegral f w := by
  unfold corePairIntegral
  exact integral_scalar_split
    (fun x : Boson 2 => inner ℂ (f x) (u x))
    (fun x : Boson 2 => inner ℂ (f x) (v x))
    (fun x : Boson 2 => inner ℂ (f x) (w x)) hs hv hw

#check corePairIntegral_split

/-- Split the exact complex weighted anticommutator integral into its two integrable terms. -/
theorem originalRegulatedAnticommutator_integral_split (M : AlgebraData 2) {ε : ℝ}
    (hε : 0 < ε) (f : SmoothCore 2) :
    corePairIntegral f (originalRegulatedAnticommutatorValue M ε f) =
      corePairIntegral f (originalRegulatedGeneratorValue M ε f) +
        corePairIntegral f (originalRegulatedCutoffCorrectionValue M ε f) :=
  corePairIntegral_split f
    (originalRegulatedAnticommutatorValue M ε f)
    (originalRegulatedGeneratorValue M ε f)
    (originalRegulatedCutoffCorrectionValue M ε f)
    (anticommutator_inner_split M ε f) (generator_inner_integrable M hε f)
    (correction_inner_integrable M hε f)

#check originalRegulatedAnticommutator_integral_split

#print axioms originalRegulatedAnticommutator_integral_split

/-- The mixed charge–tau and cutoff bounds control the real regulated generator form. -/
theorem originalRegulatedGenerator_integral_re_le (M : AlgebraData 2) {ε : ℝ}
    (hε : 0 < ε) (f : SmoothCore 2) (hiso : OriginalRegulatedNinthAxisMoment ε f) :
    (∫ x : Boson 2, inner ℂ (f x) (originalRegulatedGeneratorValue M ε f x)).re ≤
      8 * Real.sqrt (M.coreForm f * ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 / 28) +
      2 * Real.sqrt (8 / 28 : ℝ) * ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 := by
  let t : ℂ := corePairIntegral f (originalRegulatedAnticommutatorValue M ε f)
  let g : ℂ := corePairIntegral f (originalRegulatedGeneratorValue M ε f)
  let c : ℂ := corePairIntegral f (originalRegulatedCutoffCorrectionValue M ε f)
  let A : ℝ := ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2
  let B : ℝ := 8 * Real.sqrt (M.coreForm f * A / 28)
  let D : ℝ := 2 * Real.sqrt (8 / 28 : ℝ) * A
  have hsplit : t = g + c := originalRegulatedAnticommutator_integral_split M hε f
  have hre : t.re = g.re + c.re :=
    (congrArg Complex.re hsplit).trans (Complex.add_re g c)
  have hsum : g.re + c.re ≤ B := by
    calc
      g.re + c.re = t.re := hre.symm
      _ = _ := originalRegulatedWeightedAnticommutator_diagonal_re M hε f
      _ ≤ B := originalRegulatedMixedChargeTau_le M hε f hiso
  have hc : |c.re| ≤ D := originalRegulatedCutoffCorrection_integral_abs_re_le M hε f hiso
  change g.re ≤ B + D
  calc
    g.re ≤ B - c.re := le_sub_iff_add_le.mpr hsum
    _ = B + -c.re := sub_eq_add_neg _ _
    _ ≤ B + D := add_le_add (le_refl B) ((neg_le_abs _).trans hc)

#print axioms originalRegulatedGenerator_integral_re_le
end
end FCP.BFSSP3AuxHardyG18HBD42
