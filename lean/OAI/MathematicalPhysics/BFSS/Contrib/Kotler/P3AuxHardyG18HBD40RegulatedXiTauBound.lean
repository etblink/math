import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD39RegulatedChargeTauBound

/-! The weighted Xi norm and the Hilbert pairing used in the cutoff correction. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD40
noncomputable section
open MeasureTheory
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyX0OriginalXiNormAndCutoff
open FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD38 FCP.BFSSP3AuxHardyG18HBD39
open scoped BigOperators

private def xiCore (M : AlgebraData 2) (a : SpinIndex) :
    SmoothCore 2 →ₗ[ℂ] SmoothCore 2 :=
  ∑ i : SpaceIndex, ∑ B : ColorIndex 2, ∑ b : SpinIndex,
    (M.gamma i a b : ℂ) • (M.fermionAction b B).comp (position i B)

private theorem xiCore_apply (M : AlgebraData 2) (a : SpinIndex)
    (f : SmoothCore 2) (x : Boson 2) :
    xiCore M a f x = originalHardyXi M a x (f x) := by
  rw [originalHardyXi_apply]
  simp only [xiCore, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    _root_.sum_apply, IsSMulApply.smul_apply, fermionAction_apply, position_apply, map_smul,
    smul_smul, Complex.ofReal_mul]

/-- The original principal symbol applied on the smooth core and multiplied by the regulator. -/
def originalRegulatedWeightedXi (M : AlgebraData 2) {ε : ℝ} (hε : 0 < ε)
    (a : SpinIndex) : SmoothCore 2 →ₗ[ℂ] SmoothCore 2 :=
  (realCutoff (regulatedHardyWeight ε) (FCP.BFSSP3AuxHardyG18HBD37.regulatedHardyWeight_contDiff hε)).comp (xiCore M a)

theorem originalRegulatedWeightedXi_apply (M : AlgebraData 2) {ε : ℝ} (hε : 0 < ε)
    (a : SpinIndex) (f : SmoothCore 2) (x : Boson 2) :
    originalRegulatedWeightedXi M hε a f x =
      (regulatedHardyWeight ε x : ℂ) • originalHardyXi M a x (f x) := by
  change (regulatedHardyWeight ε x : ℂ) • xiCore M a f x = _
  rw [xiCore_apply]

private theorem weightedXi_sq (M : AlgebraData 2) {ε : ℝ} (hε : 0 < ε)
    (a : SpinIndex) (f : SmoothCore 2) (x : Boson 2) :
    ‖originalRegulatedWeightedXi M hε a f x‖ ^ 2 = regulatedHardyWeight ε x ^ 2 *
      ‖originalHardyXi M a x (f x)‖ ^ 2 := by
  rw [originalRegulatedWeightedXi_apply, norm_smul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem originalRegulatedWeightedXi_normSum_le (M : AlgebraData 2) {ε : ℝ} (hε : 0 < ε)
    (f : SmoothCore 2) :
    (∑ a : SpinIndex, ‖coreToL2 (originalRegulatedWeightedXi M hε a f)‖ ^ 2) ≤
      8 * ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 := by
  have hnorm :
      (∑ a : SpinIndex, ‖coreToL2 (originalRegulatedWeightedXi M hε a f)‖ ^ 2) =
        ∫ x : Boson 2, ∑ a : SpinIndex, ‖originalRegulatedWeightedXi M hε a f x‖ ^ 2 := by
    simp only [coreToL2_norm_sq]
    exact (integral_finsetSum Finset.univ
      (fun a _ => coreNormSq_integrable (originalRegulatedWeightedXi M hε a f))).symm
  rw [hnorm]
  refine le_of_eq_of_le ?_ (originalRegulatedXi_integral_le M hε f)
  apply integral_congr_ae
  filter_upwards [] with x
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => weightedXi_sq M hε a f x)

#print axioms originalRegulatedWeightedXi_normSum_le

private theorem finite_xiTau_le (u v : SpinIndex → FullL2 2) {A : ℝ} (hA : 0 ≤ A)
    (hu : (∑ a : SpinIndex, ‖u a‖ ^ 2) ≤ 8 * A)
    (hv : (∑ a : SpinIndex, ‖v a‖ ^ 2) ≤ (1 / 28 : ℝ) * A) :
    2 * |(Complex.I * (∑ a : SpinIndex, inner ℂ (u a) (v a))).re| ≤
      2 * Real.sqrt (8 / 28 : ℝ) * A := by
  have hcs : ‖∑ a : SpinIndex, inner ℂ (u a) (v a)‖ ≤
      Real.sqrt (∑ a : SpinIndex, ‖u a‖ ^ 2) * Real.sqrt (∑ a : SpinIndex, ‖v a‖ ^ 2) :=
    (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (fun a _ => norm_inner_le_norm (u a) (v a))).trans
        (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a => ‖u a‖) (fun a => ‖v a‖)))
  have hnorm : |(Complex.I * (∑ a : SpinIndex, inner ℂ (u a) (v a))).re| ≤
      ‖∑ a : SpinIndex, inner ℂ (u a) (v a)‖ := by
    simpa only [norm_mul, Complex.norm_I, one_mul] using
      (Complex.abs_re_le_norm (Complex.I * (∑ a : SpinIndex, inner ℂ (u a) (v a))))
  have hbound := mul_le_mul (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hv)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc
    _ ≤ 2 * (Real.sqrt (8 * A) * Real.sqrt ((1 / 28 : ℝ) * A)) :=
      mul_le_mul_of_nonneg_left (hnorm.trans (hcs.trans hbound)) (by norm_num)
    _ = _ := by
      rw [← Real.sqrt_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hA),
        show (8 * A) * ((1 / 28 : ℝ) * A) = (8 / 28 : ℝ) * A ^ 2 by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8 / 28), Real.sqrt_sq hA, mul_assoc]

/-- Bound the absolute real part of the regulated Xi and tau Hilbert pairing. -/
theorem originalRegulatedXiTauPairing_le (M : AlgebraData 2) {ε : ℝ} (hε : 0 < ε)
    (f : SmoothCore 2) (hiso : OriginalRegulatedNinthAxisMoment ε f) :
    2 * |(Complex.I * (∑ a : SpinIndex, inner ℂ
      (coreToL2 (originalRegulatedWeightedXi M hε a f))
      (coreToL2 (originalRegulatedWeightedTau M hε a f)))).re| ≤
      2 * Real.sqrt (8 / 28 : ℝ) * ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 :=
  finite_xiTau_le
    (fun a => coreToL2 (originalRegulatedWeightedXi M hε a f))
    (fun a => coreToL2 (originalRegulatedWeightedTau M hε a f))
    (sq_nonneg _) (originalRegulatedWeightedXi_normSum_le M hε f)
    (originalRegulatedWeightedTau_normSum_le M hε f hiso)

#print axioms originalRegulatedXiTauPairing_le
end
end FCP.BFSSP3AuxHardyG18HBD40
