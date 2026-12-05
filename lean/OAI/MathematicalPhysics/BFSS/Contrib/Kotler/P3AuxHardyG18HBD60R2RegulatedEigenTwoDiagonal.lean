import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD41RegulatedCutoffCorrection

/-! Isolate the regulated diagonal pairing under the pointwise eigenvalue premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD60R2
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyX0OriginalXiNormAndCutoff
open FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD37 FCP.BFSSP3AuxHardyG18HBD38
open FCP.BFSSP3AuxHardyG18HBD40 FCP.BFSSP3AuxHardyG18HBD41
open scoped BigOperators

-- Reuse the pointwise decomposition from G18HBD41. Its local helpers are private.
private theorem weightedTau_apply (M : AlgebraData 2) {ε : ℝ} (hε : 0 < ε)
    (a : SpinIndex) (f : SmoothCore 2) (x : Boson 2) :
    originalRegulatedWeightedTau M hε a f x =
      (regulatedHardyWeight ε x : ℂ) • originalFourPlaneTauCore M a f x := rfl

private theorem cutoffFiber_pair (Xi : Fermion 2 →L[ℂ] Fermion 2)
    (hXi : ∀ v w : Fermion 2, inner ℂ (Xi v) w = inner ℂ v (Xi w))
    (r : ℝ) (v w : Fermion 2) :
    inner ℂ v (((2 : ℂ) * Complex.I * (r : ℂ) ^ 2) • Xi w) =
      ((2 : ℂ) * Complex.I) * inner ℂ ((r : ℂ) • Xi v) ((r : ℂ) • w) := by
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hXi v w]
  ring

private theorem cutoffValue_pair (M : AlgebraData 2) {ε : ℝ} (hε : 0 < ε)
    (f : SmoothCore 2) (x : Boson 2) :
    inner ℂ (f x) (originalRegulatedCutoffCorrectionValue M ε f x) =
      ((2 : ℂ) * Complex.I) * (∑ a : SpinIndex, inner ℂ
        (originalRegulatedWeightedXi M hε a f x)
        (originalRegulatedWeightedTau M hε a f x)) := by
  unfold originalRegulatedCutoffCorrectionValue
  rw [Finset.smul_sum, inner_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [originalRegulatedWeightedXi_apply M hε a f x, weightedTau_apply M hε a f x]
  have hXi (v w : Fermion 2) :
      inner ℂ (originalHardyXi M a x v) w = inner ℂ v (originalHardyXi M a x w) :=
    (M.cliffordLinear_selfAdjoint (M.principalCoefficients (Pi.single a 1) x)).isSymmetric v w
  exact cutoffFiber_pair (originalHardyXi M a x) hXi
    (regulatedHardyWeight ε x) (f x) (originalFourPlaneTauCore M a f x)

#check cutoffValue_pair

private theorem cutoff_inner_integrable (M : AlgebraData 2) {ε : ℝ}
    (hε : 0 < ε) (f : SmoothCore 2) :
    Integrable (fun x : Boson 2 =>
      inner ℂ (f x) (originalRegulatedCutoffCorrectionValue M ε f x)) := by
  let pair (a : SpinIndex) (x : Boson 2) : ℂ :=
    inner ℂ (originalRegulatedWeightedXi M hε a f x)
      (originalRegulatedWeightedTau M hε a f x)
  have hpair (a : SpinIndex) : Integrable (pair a) :=
    coreInner_integrable (originalRegulatedWeightedXi M hε a f)
      (originalRegulatedWeightedTau M hε a f)
  have hsum : Integrable (fun x : Boson 2 => ∑ a : SpinIndex, pair a x) :=
    integrable_finsetSum Finset.univ (fun a _ => hpair a)
  have hweighted : Integrable (fun x : Boson 2 =>
      ((2 : ℂ) * Complex.I) * (∑ a : SpinIndex, pair a x)) :=
    hsum.const_mul ((2 : ℂ) * Complex.I)
  exact hweighted.congr
    (Filter.Eventually.of_forall (fun x => (cutoffValue_pair M hε f x).symm))

#check cutoff_inner_integrable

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

#check eigen_inner
#check integral_complex_split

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

#print axioms originalRegulatedEigenTwo_diagonal_re
end
end FCP.BFSSP3AuxHardyG18HBD60R2
