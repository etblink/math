import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD40RegulatedXiTauBound

/-! Identify the literal cutoff correction with its weighted Hilbert pairing. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD41
noncomputable section
open MeasureTheory
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyX0OriginalXiNormAndCutoff
open FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD37 FCP.BFSSP3AuxHardyG18HBD38
open FCP.BFSSP3AuxHardyG18HBD39 FCP.BFSSP3AuxHardyG18HBD40
open scoped BigOperators

/-- The cutoff summand in the exact G18HBD38 anticommutator value. -/
def originalRegulatedCutoffCorrectionValue (M : AlgebraData 2) (ε : ℝ)
    (f : SmoothCore 2) (x : Boson 2) : Fermion 2 :=
  ((2 : ℂ) * Complex.I * (regulatedHardyWeight ε x : ℂ) ^ 2) •
    (∑ a : SpinIndex, originalHardyXi M a x (originalFourPlaneTauCore M a f x))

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

private theorem spinCorePair_integral (u v : SpinIndex → SmoothCore 2) :
    (∑ a : SpinIndex, inner ℂ (coreToL2 (u a)) (coreToL2 (v a))) =
      ∫ x : Boson 2, ∑ a : SpinIndex, inner ℂ (u a x) (v a x) := by
  simp only [coreToL2_inner]
  exact (integral_finsetSum Finset.univ (fun a _ => coreInner_integrable (u a) (v a))).symm

/-- The exact complex correction integral, with the sign and factor from G18HBD38. -/
theorem originalRegulatedCutoffCorrection_integral (M : AlgebraData 2) {ε : ℝ}
    (hε : 0 < ε) (f : SmoothCore 2) :
    (∫ x : Boson 2, inner ℂ (f x) (originalRegulatedCutoffCorrectionValue M ε f x)) =
      (2 : ℂ) * (Complex.I * (∑ a : SpinIndex, inner ℂ
        (coreToL2 (originalRegulatedWeightedXi M hε a f))
        (coreToL2 (originalRegulatedWeightedTau M hε a f)))) := by
  let u : SpinIndex → SmoothCore 2 := fun a => originalRegulatedWeightedXi M hε a f
  let v : SpinIndex → SmoothCore 2 := fun a => originalRegulatedWeightedTau M hε a f
  calc
    _ = ∫ x : Boson 2, ((2 : ℂ) * Complex.I) *
        (∑ a : SpinIndex, inner ℂ (u a x) (v a x)) := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact cutoffValue_pair M hε f x
    _ = ((2 : ℂ) * Complex.I) *
        (∑ a : SpinIndex, inner ℂ (coreToL2 (u a)) (coreToL2 (v a))) := by
      rw [integral_const_mul, ← spinCorePair_integral u v]
    _ = _ := mul_assoc _ _ _

#print axioms originalRegulatedCutoffCorrection_integral

/-- Transfer the qualified G18HBD40 bound to the literal cutoff correction. -/
theorem originalRegulatedCutoffCorrection_integral_abs_re_le (M : AlgebraData 2) {ε : ℝ}
    (hε : 0 < ε) (f : SmoothCore 2) (hiso : OriginalRegulatedNinthAxisMoment ε f) :
    |(∫ x : Boson 2, inner ℂ (f x) (originalRegulatedCutoffCorrectionValue M ε f x)).re| ≤
      2 * Real.sqrt (8 / 28 : ℝ) * ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 := by
  have hre (z : ℂ) : ((2 : ℂ) * z).re = 2 * z.re := by
    simp [Complex.mul_re]
  rw [originalRegulatedCutoffCorrection_integral M hε f, hre, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact originalRegulatedXiTauPairing_le M hε f hiso

#print axioms originalRegulatedCutoffCorrection_integral_abs_re_le
end
end FCP.BFSSP3AuxHardyG18HBD41
