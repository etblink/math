import SharpHardy

/-! Uncompiled candidate. Only refine the last scalar absorption in SharpHardy.
Keep all pointwise identities and the first moment unchanged. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.Fixed52RefinedHardy
noncomputable section
open MeasureTheory Finset OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.GroupedPairing FCP.ChargeProjectors FCP.ProjectedNorms FCP.ProjectedHardy FCP.RankSplit
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction FCP.BFSSP3AuxHardyG5OriginalPotentialTauCAR FCP.BFSSP3AuxHardyG15OriginalTauCoefficientNormReduction FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic FCP.BFSSP3AuxHardyX0OriginalXiNormAndCutoff
open FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD37 FCP.BFSSP3AuxHardyG18HBD38 FCP.BFSSP3AuxHardyG18HBD39 FCP.BFSSP3AuxHardyG18HBD40 FCP.BFSSP3AuxHardyG18HBD41
open FCP.BFSSP3AuxHardyG18HBD46 FCP.BFSSP3AuxHardyG18HBD59 FCP.BFSSP3AuxHardyG18HBD60NamedScalarInputs FCP.BFSSP3AuxHardyG18HBD60NamedMixedEstimate
open FCP.BFSSP3AuxHardyG18HBD67A FCP.BFSSP3AuxHardyG18HBD67B FCP.BFSSP3AuxHardyG18HBD68B FCP.BFSSP3AuxHardyG18HBD68C
open FCP.SharpHardy

theorem cap_refined_lt : cap2 < 102997 / 100000 := by
  unfold cap2 aff
  norm_num

theorem absorb_refined {a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (h : 2 * a ≤ 2 * S * √(e * a) + cap2 * a) : a ≤ 5743 / 2500 * e := by
  have h0 : 97003 / 100000 * a ≤ 2 * (183777 / 250000) * √(e * a) := by
    have h1 : cap2 * a ≤ 102997 / 100000 * a := mul_le_mul_of_nonneg_right cap_refined_lt.le ha
    have h2 : S * √(e * a) ≤ 183777 / 250000 * √(e * a) := mul_le_mul_of_nonneg_right AngularScalar.S_lt'.le (Real.sqrt_nonneg _)
    linarith
  rcases ha.eq_or_lt with rfl | ha'
  · positivity
  have h1 : a ≤ 2 * (183777 / 250000) / (97003 / 100000) * √(e * a) := by rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]; linarith
  have h2 := pow_le_pow_left₀ ha h1 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg he ha)] at h2
  have h3 : a * a ≤ 5743 / 2500 * e * a := by
    have : (2 * (183777 / 250000) / (97003 / 100000) : ℝ) ^ 2 * (e * a) ≤ 5743 / 2500 * (e * a) := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg he ha)
    nlinarith
  exact le_of_mul_le_mul_right h3 ha'

theorem column_hardy_refined {ε : ℝ} (hε : 0 < ε) (φ : SpinIndex → pairedGaugeData.invariantCore) (hc : PairedSmoothColumnIntertwines (fun b => (φ b).val)) (a : SpinIndex) :
    ‖originalReciprocalFullL2CLM hε (coreToL2 (φ a).val)‖ ^ 2 ≤ 5743 / 2500 * ‖coreToL2 (pairedAlgebraData.charge a (φ a).val)‖ ^ 2 := by
  have hJ : ∀ X, originalFourPlaneGeneratorValue pairedAlgebraData (top φ).val X = (2 : ℂ) • (top φ).val X := by rw [top_val]; exact pairedHighestSpinorCore_eigen _ hc
  have hm : OriginalRegulatedNinthAxisMoment ε (top φ).val := by rw [top_val]; exact originalRegulatedNinthAxisMoment_smoothColumn_sum hε _ hc _
  have hmix : 2 * massValue hε (top φ).val ≤ 2 * S * √(pairedAlgebraData.coreForm (top φ).val * massValue hε (top φ).val) + cap2 * massValue hε (top φ).val := by
    have h1 := diagonalValue_eq pairedAlgebraData hε (top φ).val hJ
    have h2 := AngularHardy.charge_part hε (top φ) hm
    have h3 := cutoff_le2 hε (top φ).val hm
    have h4 : cap2 * radial ε (top φ).val ≤ cap2 * massValue hε (top φ).val := mul_le_mul_of_nonneg_left (radial_le hε _) cap2_pos
    linarith [neg_le_abs (cutoffValue pairedAlgebraData ε (top φ).val)]
  have hpos : 0 < ∑ b, ‖fourPlaneHighestSpinor b‖ ^ 2 := by
    have hle := single_le_sum (f := fun b => ‖fourPlaneHighestSpinor b‖ ^ 2) (fun b _ => sq_nonneg _) (mem_univ (8 : SpinIndex))
    rw [fourPlaneHighestSpinor_coord_eight, norm_one, one_pow] at hle
    exact lt_of_lt_of_le one_pos hle
  have h : massValue hε (top φ).val ≤ 5743 / 2500 * pairedAlgebraData.coreForm (top φ).val := absorb_refined (sq_nonneg _) (pairedAlgebraData.coreForm_nonneg _) hmix
  unfold massValue at h
  rw [top_val, pairedReciprocal_column_norm_sq hε _ hc fourPlaneHighestSpinor a, pairedCoreForm_column _ hc fourPlaneHighestSpinor a, mul_left_comm (5743 / 2500 : ℝ)] at h
  exact ((mul_le_mul_iff_right₀ hpos).mp h).trans_eq (congrArg ((5743 / 2500 : ℝ) * ·) (FCP.BFSSCSQE0.originalBasisEnergy a (φ a)).symm)

theorem column_bound : AngularEndpoint.ColumnBound (5743 / 2500) :=
  ⟨fun _ hε φ hc a => column_hardy_refined hε φ hc a⟩

#print axioms cap_refined_lt
#print axioms absorb_refined
#print axioms column_bound

end
end FCP.Fixed52RefinedHardy
