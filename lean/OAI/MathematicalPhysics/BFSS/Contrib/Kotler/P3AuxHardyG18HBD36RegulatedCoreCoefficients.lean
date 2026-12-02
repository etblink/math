import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG17TauMoment
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyX0OriginalXiNormAndCutoff
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxG0B0OriginalReciprocalFullL2AEMultiplication
import OAI.MathematicalPhysics.BFSS.MassiveMoments

/-! Weighted smooth-core coefficient bounds for the original regulated Hardy argument. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD36
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSP3AuxR0AOriginalRadialScalar FCP.BFSSP3AuxR0B1OriginalReciprocalLpInfinity
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxG0B0OriginalReciprocalFullL2AEMultiplication
open FCP.BFSSP3AuxHardyG5OriginalPotentialTauCAR FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic
open FCP.BFSSP3AuxHardyG17TauMoment FCP.BFSSP3AuxHardyX0OriginalXiNormAndCutoff
open MeasureTheory
open scoped BigOperators

/-- The square of the original reciprocal radial multiplier. -/
def regulatedHardyWeight (ε : ℝ) (x : Boson 2) : ℝ :=
  (originalRadialWeight ε x ^ 2)⁻¹

private theorem regulatedHardyWeight_continuous {ε : ℝ} (hε : 0 < ε) :
    Continuous (regulatedHardyWeight ε) :=
  ((originalRadialWeight_continuous ε).pow 2).inv₀
    (fun x => ne_of_gt (pow_pos (originalRadialWeight_pos hε x) 2))

private theorem originalReciprocalField_sq (ε : ℝ) (x : Boson 2) :
    ‖originalReciprocalField ε x‖ ^ 2 = regulatedHardyWeight ε x := by
  have hw : 0 ≤ originalRadialWeight ε x := Real.sqrt_nonneg _
  unfold originalReciprocalField regulatedHardyWeight
  simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw, inv_pow]

/-- The squared norm of the bounded reciprocal action equals the weighted core integral. -/
theorem originalRegulatedReciprocal_core_norm_sq {ε : ℝ} (hε : 0 < ε) (f : SmoothCore 2) :
    ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 =
      ∫ x, regulatedHardyWeight ε x * ‖f x‖ ^ 2 := by
  let v := originalReciprocalFullL2CLM hε (coreToL2 f)
  calc
    ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 = RCLike.re (inner ℂ v v) :=
      norm_sq_eq_re_inner (𝕜 := ℂ) v
    _ = ∫ x, ‖v x‖ ^ 2 := by
      rw [L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
      simp only [inner_self_eq_norm_sq]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [originalReciprocalFullL2CLM_ae_originalField hε (coreToL2 f),
        coreToL2_ae f] with x hx hfx
      have hvx : v x = originalReciprocalField ε x • (coreToL2 f) x := hx
      rw [hvx, hfx, norm_smul, mul_pow, originalReciprocalField_sq]

private theorem regulatedHardyWeight_sq_radial_le {ε : ℝ} (hε : 0 < ε) (x : Boson 2) :
    regulatedHardyWeight ε x ^ 2 * ‖x‖ ^ 2 ≤ regulatedHardyWeight ε x := by
  let s := originalRadialWeight ε x ^ 2
  have hs : 0 < s := pow_pos (originalRadialWeight_pos hε x) 2
  have hle : ‖x‖ ^ 2 ≤ s := by
    change ‖x‖ ^ 2 ≤ originalRadialWeight ε x ^ 2
    rw [originalRadialWeight_sq]
    exact le_add_of_nonneg_right (sq_nonneg ε)
  change (s⁻¹) ^ 2 * ‖x‖ ^ 2 ≤ s⁻¹
  calc
    _ ≤ (s⁻¹) ^ 2 * s := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    _ = s⁻¹ * (s⁻¹ * s) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (ne_of_gt hs), mul_one]

private theorem regulatedRadial_integrable {ε : ℝ} (hε : 0 < ε) (f : SmoothCore 2) :
    Integrable (fun x => regulatedHardyWeight ε x ^ 2 * ‖x‖ ^ 2 * ‖f x‖ ^ 2) :=
  weighted_core_square_integrable _
    (((regulatedHardyWeight_continuous hε).pow 2).mul (continuous_norm.pow 2)) f

/-- The radial moment with the squared weight is bounded by the original reciprocal norm. -/
theorem originalRegulatedRadialMoment_le {ε : ℝ} (hε : 0 < ε) (f : SmoothCore 2) :
    (∫ x, regulatedHardyWeight ε x ^ 2 * ‖x‖ ^ 2 * ‖f x‖ ^ 2) ≤
      ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 := by
  rw [originalRegulatedReciprocal_core_norm_sq]
  exact integral_mono (regulatedRadial_integrable hε f)
    (weighted_core_square_integrable _ (regulatedHardyWeight_continuous hε) f)
    (fun x => mul_le_mul_of_nonneg_right (regulatedHardyWeight_sq_radial_le hε x) (sq_nonneg _))

/-- The original Xi symbol contributes at most eight times the regulated squared norm. -/
theorem originalRegulatedXi_integral_le (M : AlgebraData 2) {ε : ℝ} (hε : 0 < ε)
    (f : SmoothCore 2) :
    (∫ x, regulatedHardyWeight ε x ^ 2 *
      (∑ a : SpinIndex, ‖originalHardyXi M a x (f x)‖ ^ 2)) ≤
      8 * ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 := by
  have hpoint (x : Boson 2) :
      regulatedHardyWeight ε x ^ 2 * (∑ a : SpinIndex, ‖originalHardyXi M a x (f x)‖ ^ 2) =
      8 * (regulatedHardyWeight ε x ^ 2 * ‖x‖ ^ 2 * ‖f x‖ ^ 2) := by
    rw [originalHardyXi_sum_norm_sq]
    ring
  simp_rw [hpoint]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (originalRegulatedRadialMoment_le hε f) (by norm_num)

private theorem regulatedNinthAxis_integrable {ε : ℝ} (hε : 0 < ε) (f : SmoothCore 2) :
    Integrable (fun x : Boson 2 => regulatedHardyWeight ε x ^ 2 *
      (∑ A : ColorIndex 2, (x (8, A)) ^ 2) * ‖f x‖ ^ 2) := by
  have haxis : Continuous (fun x : Boson 2 => ∑ A : ColorIndex 2, (x (8, A)) ^ 2) := by
    refine continuous_finsetSum Finset.univ fun A _ => ?_
    exact (PiLp.continuous_apply 2 (fun _ : SpaceIndex × ColorIndex 2 => ℝ) (8, A)).pow 2
  exact weighted_core_square_integrable _
    (((regulatedHardyWeight_continuous hε).pow 2).mul haxis) f

/-- Under the ninth-axis moment identity, the weighted four-plane tau term has the 1/28 bound. -/
theorem originalRegulatedTau_integral_le (M : AlgebraData 2) {ε : ℝ} (hε : 0 < ε)
    (f : SmoothCore 2)
    (hiso : (∫ x : Boson 2, regulatedHardyWeight ε x ^ 2 *
      (∑ A : ColorIndex 2, (x (8, A)) ^ 2) * ‖f x‖ ^ 2) =
      (∫ x, regulatedHardyWeight ε x ^ 2 * ‖x‖ ^ 2 * ‖f x‖ ^ 2) / 9) :
    (∫ x, regulatedHardyWeight ε x ^ 2 *
      (∑ a : SpinIndex,
        ‖(∑ t : Fin 4, originalHardyTau M (planeLeft t) (planeRight t) a x) (f x)‖ ^ 2)) ≤
      (1 / 28 : ℝ) * ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 := by
  calc
    _ = (1 / 28 : ℝ) * ∫ x, regulatedHardyWeight ε x ^ 2 * ‖x‖ ^ 2 * ‖f x‖ ^ 2 :=
      originalHardyTau_weighted_integral M (fun x => regulatedHardyWeight ε x ^ 2) f
        (regulatedRadial_integrable hε f) (regulatedNinthAxis_integrable hε f) hiso
    _ ≤ _ := mul_le_mul_of_nonneg_left (originalRegulatedRadialMoment_le hε f) (by norm_num)

#print axioms originalRegulatedReciprocal_core_norm_sq
#print axioms originalRegulatedRadialMoment_le
#print axioms originalRegulatedXi_integral_le
#print axioms originalRegulatedTau_integral_le
end
end FCP.BFSSP3AuxHardyG18HBD36
