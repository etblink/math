import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD38RegulatedWeightedPairing

/-! Bound the mixed charge and weighted tau term in the original smooth-core pairing. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD39
noncomputable section
open MeasureTheory
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyG5OriginalPotentialTauCAR FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic
open FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD37 FCP.BFSSP3AuxHardyG18HBD38
open scoped BigOperators

/-- The ninth-axis moment required by the qualified four-plane tau bound. -/
def OriginalRegulatedNinthAxisMoment (ε : ℝ) (f : SmoothCore 2) : Prop :=
  (∫ x : Boson 2, regulatedHardyWeight ε x ^ 2 *
    (∑ B : ColorIndex 2, (x (8, B)) ^ 2) * ‖f x‖ ^ 2) =
    (∫ x : Boson 2, regulatedHardyWeight ε x ^ 2 * ‖x‖ ^ 2 * ‖f x‖ ^ 2) / 9

private theorem sum_core_norm_sq (b : SpinIndex → SmoothCore 2) :
    (∑ a : SpinIndex, ‖coreToL2 (b a)‖ ^ 2) =
      ∫ x : Boson 2, ∑ a : SpinIndex, ‖b a x‖ ^ 2 := by
  simp only [coreToL2_norm_sq]
  exact (integral_finsetSum Finset.univ (fun a _ => coreNormSq_integrable (b a))).symm

private theorem weightedTau_eval (M : AlgebraData 2) {ε : ℝ} (hε : 0 < ε)
    (a : SpinIndex) (f : SmoothCore 2) (x : Boson 2) :
    originalRegulatedWeightedTau M hε a f x =
      (regulatedHardyWeight ε x : ℂ) • originalFourPlaneTauCore M a f x := rfl

private theorem weightedTau_sq (M : AlgebraData 2) {ε : ℝ} (hε : 0 < ε)
    (a : SpinIndex) (f : SmoothCore 2) (x : Boson 2) :
    ‖originalRegulatedWeightedTau M hε a f x‖ ^ 2 = regulatedHardyWeight ε x ^ 2 *
      ‖(∑ t : Fin 4, originalHardyTau M (planeLeft t) (planeRight t) a x) (f x)‖ ^ 2 := by
  rw [weightedTau_eval M hε a f x, originalFourPlaneTauCore_apply M a f x, norm_smul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem originalRegulatedWeightedTau_normSum_le (M : AlgebraData 2) {ε : ℝ} (hε : 0 < ε)
    (f : SmoothCore 2) (hiso : OriginalRegulatedNinthAxisMoment ε f) :
    (∑ a : SpinIndex, ‖coreToL2 (originalRegulatedWeightedTau M hε a f)‖ ^ 2) ≤
      (1 / 28 : ℝ) * ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 := by
  unfold OriginalRegulatedNinthAxisMoment at hiso
  have h := originalRegulatedTau_integral_le M hε f hiso
  have hnorm := sum_core_norm_sq (fun a => originalRegulatedWeightedTau M hε a f)
  rw [hnorm]
  refine le_of_eq_of_le ?_ h
  apply integral_congr_ae
  filter_upwards [] with x
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => weightedTau_sq M hε a f x)

#print axioms originalRegulatedWeightedTau_normSum_le

private theorem finite_mixed_chargeTau_le (u v : SpinIndex → FullL2 2) {A E : ℝ}
    (he : 0 ≤ E) (hu : (∑ a : SpinIndex, ‖u a‖ ^ 2) = 16 * E)
    (hv : (∑ a : SpinIndex, ‖v a‖ ^ 2) ≤ A / 28) :
    2 * (∑ a : SpinIndex, (inner ℂ (u a) (v a)).re) ≤
      8 * Real.sqrt (E * A / 28) := by
  have hcs : (∑ a : SpinIndex, (inner ℂ (u a) (v a)).re) ≤
      Real.sqrt (∑ a : SpinIndex, ‖u a‖ ^ 2) * Real.sqrt (∑ a : SpinIndex, ‖v a‖ ^ 2) :=
    (Finset.sum_le_sum (fun a _ =>
      (Complex.re_le_norm (inner ℂ (u a) (v a))).trans (norm_inner_le_norm (u a) (v a)))).trans
        (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a => ‖u a‖) (fun a => ‖v a‖))
  rw [hu] at hcs
  have hbound := hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) (Real.sqrt_nonneg _))
  have hfour : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  calc
    _ ≤ 2 * (Real.sqrt (16 * E) * Real.sqrt (A / 28)) :=
      mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = 2 * (4 * (Real.sqrt E * Real.sqrt (A / 28))) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), hfour, mul_assoc]
    _ = _ := by
      rw [← Real.sqrt_mul he, show E * (A / 28) = E * A / 28 by ring]
      ring

/-- The mixed term in the qualified diagonal identity is bounded by its charge energy. -/
theorem originalRegulatedMixedChargeTau_le (M : AlgebraData 2) {ε : ℝ} (hε : 0 < ε)
    (f : SmoothCore 2) (hiso : OriginalRegulatedNinthAxisMoment ε f) :
    2 * (∑ a : SpinIndex, (inner ℂ (coreToL2 (M.charge a f))
      (coreToL2 (originalRegulatedWeightedTau M hε a f))).re) ≤
      8 * Real.sqrt (M.coreForm f * ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 / 28) := by
  let u : SpinIndex → FullL2 2 := fun a => coreToL2 (M.charge a f)
  let v : SpinIndex → FullL2 2 := fun a => coreToL2 (originalRegulatedWeightedTau M hε a f)
  have hu : (∑ a : SpinIndex, ‖u a‖ ^ 2) = 16 * M.coreForm f := by
    change (∑ a : SpinIndex, ‖coreToL2 (M.charge a f)‖ ^ 2) = 16 * M.coreForm f
    unfold AlgebraData.coreForm
    ring
  have hv : (∑ a : SpinIndex, ‖v a‖ ^ 2) ≤
      ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 / 28 := by
    calc
      _ ≤ (1 / 28 : ℝ) * ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 :=
        originalRegulatedWeightedTau_normSum_le M hε f hiso
      _ = _ := by ring
  exact finite_mixed_chargeTau_le u v (M.coreForm_nonneg f) hu hv

#print axioms originalRegulatedMixedChargeTau_le
end
end FCP.BFSSP3AuxHardyG18HBD39
