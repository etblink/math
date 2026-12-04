import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD41RegulatedCutoffCorrection

/-! Insert the four-plane eigenvalue before integrating the regulated pairing. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD60
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyX0OriginalXiNormAndCutoff
open FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD37 FCP.BFSSP3AuxHardyG18HBD38
open FCP.BFSSP3AuxHardyG18HBD39 FCP.BFSSP3AuxHardyG18HBD40 FCP.BFSSP3AuxHardyG18HBD41
open scoped BigOperators

private theorem scaled_core_sum_value (p : SpinIndex → SmoothCore 2)
    (x : Boson 2) (r w : ℂ) (v : SpinIndex → Fermion 2) (hp : ∀ a, p a x = w • v a) :
    (r • ∑ a : SpinIndex, p a) x = (r * w) • ∑ a : SpinIndex, v a := by
  let ev : SmoothCore 2 →ₗ[ℂ] Fermion 2 :=
    { toFun := fun f => f x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  calc
    _ = r • ∑ a : SpinIndex, p a x := by
      change ev (r • ∑ a : SpinIndex, p a) = r • ∑ a : SpinIndex, ev (p a)
      rw [map_smul, map_sum]
    _ = r • ∑ a : SpinIndex, w • v a :=
      congrArg (fun z : Fermion 2 => r • z) (Finset.sum_congr rfl fun a _ => hp a)
    _ = _ := by rw [← Finset.smul_sum, smul_smul]

set_option maxHeartbeats 600000 in
private theorem cutoff_inner_integrable (M : AlgebraData 2) {ε : ℝ}
    (hε : 0 < ε) (f : SmoothCore 2) :
    Integrable (fun x : Boson 2 => inner ℂ (f x) (originalRegulatedCutoffCorrectionValue M ε f x)) := by
  let p : SpinIndex → SmoothCore 2 := fun a =>
    originalRegulatedWeightedXi M hε a (originalRegulatedWeightedTau M hε a f)
  let c : SmoothCore 2 := ((2 : ℂ) * Complex.I) • ∑ a : SpinIndex, p a
  have hcut (x : Boson 2) : c x = originalRegulatedCutoffCorrectionValue M ε f x := by
    let v : SpinIndex → Fermion 2 := fun a =>
      originalHardyXi M a x (originalFourPlaneTauCore M a f x)
    have hterm (a : SpinIndex) : p a x = (regulatedHardyWeight ε x : ℂ) ^ 2 • v a := by
      have htau : originalRegulatedWeightedTau M hε a f x =
          (regulatedHardyWeight ε x : ℂ) • originalFourPlaneTauCore M a f x := rfl
      change originalRegulatedWeightedXi M hε a (originalRegulatedWeightedTau M hε a f) x = _
      rw [originalRegulatedWeightedXi_apply, htau]
      unfold v
      rw [map_smul, smul_smul, pow_two]
    exact scaled_core_sum_value p x ((2 : ℂ) * Complex.I) ((regulatedHardyWeight ε x : ℂ) ^ 2) v hterm
  exact (coreInner_integrable f c).congr
    (Filter.Eventually.of_forall fun x => congrArg (inner ℂ (f x)) (hcut x))

private theorem eigen_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (w : ℝ) (z : E) :
    inner ℂ z ((w : ℂ) • ((2 : ℂ) • z)) = ((2 * (w * ‖z‖ ^ 2) : ℝ) : ℂ) := by
  rw [inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
  change (w : ℂ) * (2 * (‖z‖ : ℂ) ^ 2) = _
  push_cast
  ring

private theorem integral_complex_split {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (t m c : X → ℂ) (h : ∀ x, t x = m x + c x) (hm : Integrable m μ) (hc : Integrable c μ) :
    (∫ x, t x ∂μ) = (∫ x, m x ∂μ) + ∫ x, c x ∂μ :=
  (integral_congr_ae (Filter.Eventually.of_forall h)).trans (integral_add hm hc)

set_option maxHeartbeats 800000 in
/-- The real diagonal pairing becomes twice the reciprocal mass plus the literal cutoff. -/
theorem originalRegulatedEigenTwo_diagonal_re (M : AlgebraData 2) {ε : ℝ}
    (hε : 0 < ε) (f : SmoothCore 2)
    (hJ : ∀ x : Boson 2, originalFourPlaneGeneratorValue M f x = (2 : ℂ) • f x) :
    (∫ x : Boson 2, inner ℂ (f x) (originalRegulatedAnticommutatorValue M ε f x)).re =
      2 * ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 +
        (∫ x : Boson 2, inner ℂ (f x) (originalRegulatedCutoffCorrectionValue M ε f x)).re := by
  let m : Boson 2 → ℝ := fun x => regulatedHardyWeight ε x * ‖f x‖ ^ 2
  let t : Boson 2 → ℂ := fun x => inner ℂ (f x) (originalRegulatedAnticommutatorValue M ε f x)
  let c : Boson 2 → ℂ := fun x => inner ℂ (f x) (originalRegulatedCutoffCorrectionValue M ε f x)
  have hm : Integrable m := weighted_core_square_integrable (regulatedHardyWeight ε)
    (regulatedHardyWeight_contDiff hε).continuous f
  have hpoint (x : Boson 2) : t x = ((2 * m x : ℝ) : ℂ) + c x := by
    change inner ℂ (f x) ((regulatedHardyWeight ε x : ℂ) •
        originalFourPlaneGeneratorValue M f x + originalRegulatedCutoffCorrectionValue M ε f x) =
      ((2 * (regulatedHardyWeight ε x * ‖f x‖ ^ 2) : ℝ) : ℂ) + c x
    rw [inner_add_right, hJ x, eigen_inner]
  have hs := integral_complex_split (volume : Measure (Boson 2)) t
    (fun x => ((2 * m x : ℝ) : ℂ)) c hpoint (hm.const_mul (2 : ℝ)).ofReal
    (cutoff_inner_integrable M hε f)
  have hr := congrArg Complex.re hs
  simp only [Complex.add_re, integral_complex_ofReal, Complex.ofReal_re, integral_const_mul] at hr
  have hmass : (∫ x : Boson 2, m x) = ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 :=
    (originalRegulatedReciprocal_core_norm_sq hε f).symm
  rw [hmass] at hr
  exact hr

set_option maxHeartbeats 800000 in
/-- The original mixed Hardy inequality for a ninth-moment state of generator eigenvalue two. -/
theorem originalRegulatedEigenTwo_mixed_le (M : AlgebraData 2) {ε : ℝ}
    (hε : 0 < ε) (f : SmoothCore 2) (hiso : OriginalRegulatedNinthAxisMoment ε f)
    (hJ : ∀ x : Boson 2, originalFourPlaneGeneratorValue M f x = (2 : ℂ) • f x) :
    2 * ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 ≤
      8 * Real.sqrt (M.coreForm f * ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 / 28) +
      2 * Real.sqrt (8 / 28 : ℝ) * ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 := by
  let A : ℝ := ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2
  let B : ℝ := 8 * Real.sqrt (M.coreForm f * A / 28)
  let D : ℝ := 2 * Real.sqrt (8 / 28 : ℝ) * A
  let c : ℝ := (∫ x : Boson 2, inner ℂ (f x) (originalRegulatedCutoffCorrectionValue M ε f x)).re
  have hsum : 2 * A + c ≤ B := by
    calc
      2 * A + c = (∫ x : Boson 2, inner ℂ (f x)
        (originalRegulatedAnticommutatorValue M ε f x)).re :=
        (originalRegulatedEigenTwo_diagonal_re M hε f hJ).symm
      _ = _ := originalRegulatedWeightedAnticommutator_diagonal_re M hε f
      _ ≤ B := originalRegulatedMixedChargeTau_le M hε f hiso
  have hc : |c| ≤ D := originalRegulatedCutoffCorrection_integral_abs_re_le M hε f hiso
  change 2 * A ≤ B + D
  calc
    2 * A ≤ B - c := le_sub_iff_add_le.mpr hsum
    _ = B + -c := sub_eq_add_neg _ _
    _ ≤ B + D := add_le_add (le_refl B) ((neg_le_abs _).trans hc)

#print axioms originalRegulatedEigenTwo_diagonal_re
#print axioms originalRegulatedEigenTwo_mixed_le
end
end FCP.BFSSP3AuxHardyG18HBD60
