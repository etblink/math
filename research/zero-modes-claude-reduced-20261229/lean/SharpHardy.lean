import RankPartition
import AngularEndpoint

/-! LOCAL CANDIDATE, not qualified. **The column estimate with constant `23/10`, from the first moment alone.**

At each `X` the `Ξ`–`τ` pairing is bounded in the four groups of `RankPartition`, and each square root by an affine function (`√(r² L) ≤ (L/q + q r²)/2`). The result is affine in `r²` and in the square of the axis 8, so the ninth-axis moment identity (HBD59) integrates it exactly.
The higher angular moments of `AxisAverage` are not used. `column_bound : ColumnBound (23/10)` feeds the generic endpoint of `AngularEndpoint`. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.SharpHardy
noncomputable section
open MeasureTheory Finset OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.GroupedPairing FCP.ChargeProjectors FCP.ProjectedNorms FCP.ProjectedHardy FCP.RankSplit
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction FCP.BFSSP3AuxHardyG5OriginalPotentialTauCAR FCP.BFSSP3AuxHardyG15OriginalTauCoefficientNormReduction FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic FCP.BFSSP3AuxHardyX0OriginalXiNormAndCutoff
open FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD37 FCP.BFSSP3AuxHardyG18HBD38 FCP.BFSSP3AuxHardyG18HBD39 FCP.BFSSP3AuxHardyG18HBD40 FCP.BFSSP3AuxHardyG18HBD41
open FCP.BFSSP3AuxHardyG18HBD46 FCP.BFSSP3AuxHardyG18HBD59 FCP.BFSSP3AuxHardyG18HBD60NamedScalarInputs FCP.BFSSP3AuxHardyG18HBD60NamedMixedEstimate
open FCP.BFSSP3AuxHardyG18HBD67A FCP.BFSSP3AuxHardyG18HBD67B FCP.BFSSP3AuxHardyG18HBD68B FCP.BFSSP3AuxHardyG18HBD68C

/-! ### Scalars. -/

theorem amgm {r L q : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L) (hq : 0 < q) : √(r * L) ≤ (L / q + q * r) / 2 := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h : ((L / q + q * r) / 2) ^ 2 - r * L = ((L / q - q * r) / 2) ^ 2 := by field_simp; ring
  linarith [sq_nonneg ((L / q - q * r) / 2)]

/-- One group: the product of the two square roots, for reals. -/
theorem root_product {r s w n α β q : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hsr : s ≤ r) (hw : 0 ≤ w) (hn : 0 ≤ n) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hq : 0 < q) :
    √(n / 2 * r * w) * √(1 / 2 * ((α * (r - s) + β * s) / 112 ^ 2) * w) ≤ ((n * α * (r - s) + n * β * s) / q + q * r) / 2 * (w / 224) := by
  have ht : 0 ≤ r - s := sub_nonneg.mpr hsr
  have hL : 0 ≤ n * α * (r - s) + n * β * s := by positivity
  have hv : 0 ≤ w / 224 := by positivity
  have e1 : √(n / 2 * r * w) * √(1 / 2 * ((α * (r - s) + β * s) / 112 ^ 2) * w) = √(r * (n * α * (r - s) + n * β * s)) * (w / 224) := by
    rw [← Real.sqrt_mul (by positivity)]
    conv_rhs => rw [← Real.sqrt_sq hv, ← Real.sqrt_mul' _ (sq_nonneg _)]
    congr 1; ring
  rw [e1]
  exact mul_le_mul_of_nonneg_right (amgm hr hL hq) hv

/-- The affine bound of the four roots, in `r²` and `s`. -/
def aff (r s : ℝ) : ℝ := (2916 * (r - s) / (50922 / 1000) + 50922 / 1000 * r) / 2 + ((100 * (r - s) + 64 * s) / (9798 / 1000) + 9798 / 1000 * r) / 2 +
  ((2628 * (r - s) + 576 * s) / (4899 / 100) + 4899 / 100 * r) / 2 + ((4 * (r - s) + 256 * s) / (5656 / 1000) + 5656 / 1000 * r) / 2

/-- `aff r s = α r + β s`. -/
theorem aff_eq (r s : ℝ) : aff r s = aff 1 0 * r + (aff 1 1 - aff 1 0) * s := by unfold aff; ring

/-- The averaged value, with `s` replaced by `r/9`. -/
def cap2 : ℝ := (aff 1 0 + (aff 1 1 - aff 1 0) / 9) / 112
theorem cap2_lt : cap2 < 103 / 100 := by unfold cap2 aff; norm_num
theorem cap2_pos : 0 ≤ cap2 := by unfold cap2 aff; norm_num

/-- `2a ≤ 2S√(ea) + cap2 a` gives `a ≤ (23/10) e`. -/
theorem absorb2 {a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (h : 2 * a ≤ 2 * S * √(e * a) + cap2 * a) : a ≤ 23 / 10 * e := by
  have h0 : 97 / 100 * a ≤ 2 * (183777 / 250000) * √(e * a) := by
    have h1 : cap2 * a ≤ 103 / 100 * a := mul_le_mul_of_nonneg_right cap2_lt.le ha
    have h2 : S * √(e * a) ≤ 183777 / 250000 * √(e * a) := mul_le_mul_of_nonneg_right AngularScalar.S_lt'.le (Real.sqrt_nonneg _)
    linarith
  rcases ha.eq_or_lt with rfl | ha'
  · positivity
  have h1 : a ≤ 2 * (183777 / 250000) / (97 / 100) * √(e * a) := by rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]; linarith
  have h2 := pow_le_pow_left₀ ha h1 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg he ha)] at h2
  have h3 : a * a ≤ 23 / 10 * e * a := by
    have : (2 * (183777 / 250000) / (97 / 100) : ℝ) ^ 2 * (e * a) ≤ 23 / 10 * (e * a) := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg he ha)
    nlinarith
  exact le_of_mul_le_mul_right h3 ha'

/-! ### The pointwise bound. -/

/-- The square of the axis 8. -/
def ax (X : Boson 2) : ℝ := ∑ A : ColorIndex 2, X (8, A) ^ 2

theorem ax_nonneg (X : Boson 2) : 0 ≤ ax X := sum_nonneg fun _ _ => sq_nonneg _

theorem norm_split (X : Boson 2) : ‖X‖ ^ 2 = ∑ A : ColorIndex 2, ∑ k : SpaceIndex, X (k, A) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type_right]; simp only [Real.norm_eq_abs, sq_abs]

theorem ax_le (X : Boson 2) : ax X ≤ ‖X‖ ^ 2 := by
  rw [norm_split]; unfold ax
  exact sum_le_sum fun A _ => single_le_sum (f := fun k : SpaceIndex => X (k, A) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ 8)

theorem tq_eq (X : Boson 2) (α β : ℝ) : tq X α β = α * (‖X‖ ^ 2 - ax X) + β * ax X := by
  unfold tq ax; rw [norm_split]
  have h : ∀ (A : ColorIndex 2), ∑ k : SpaceIndex, (if k = 8 then β else α) * X (k, A) ^ 2 = α * ∑ k : SpaceIndex, X (k, A) ^ 2 + (β - α) * X (8, A) ^ 2 := fun A => by
    have e : ∀ k : SpaceIndex, (if k = 8 then β else α) * X (k, A) ^ 2 = α * X (k, A) ^ 2 + if k = 8 then (β - α) * X (k, A) ^ 2 else 0 := fun k => by split_ifs <;> ring
    simp_rw [e]
    rw [sum_add_distrib, ← mul_sum, sum_ite_eq', ite_eq_left (mem_univ _)]
  simp_rw [h]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]; ring

/-- **The pointwise bound** in the four groups. -/
theorem point_le2 (X : Boson 2) (v : Fermion 2) :
    ‖∑ a, inner ℂ (originalHardyXi pairedAlgebraData a X v) ((∑ t : Fin 4, originalHardyTau pairedAlgebraData (planeLeft t) (planeRight t) a X) v)‖ ≤ aff (‖X‖ ^ 2) (ax X) / 224 * ‖v‖ ^ 2 := by
  obtain ⟨e, he, hY⟩ := Y_split X
  have nx : ∀ g : Fin 4, ∑ a, ‖mix (Q e g) (fun b => originalHardyXi pairedAlgebraData b X v) a‖ ^ 2 ≤ (![6, 2, 6, 2] g : ℝ) / 2 * ‖X‖ ^ 2 * ‖v‖ ^ 2 := fun g => ((xi_point pairedAlgebraData (Q e g) X v).trans (by rw [Q_sq he])).le
  have nt : ∀ g : Fin 4, ∑ a, ‖mix (Q e g) (fun b => (∑ t : Fin 4, originalHardyTau pairedAlgebraData (planeLeft t) (planeRight t) b X) v) a‖ ^ 2 ≤ 1 / 2 * (tq X (![486, 50, 438, 2] g) (![0, 32, 96, 128] g) / 112 ^ 2) * ‖v‖ ^ 2 := fun g => by
    simp_rw [originalHardyTau_fourPlane_sum_eq_cliffordLinear]
    rw [mix_clifford_norm, ← hY g]
    refine le_of_eq (congrArg (fun z => 1 / 2 * z * ‖v‖ ^ 2) ?_)
    simp_rw [Fintype.sum_prod_type]
    rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
    exact sum_congr rfl fun A _ => sum_comm
  refine (pairing_le (Q e) (Q_symm) (Q_idem he) Q_sum _ _ _ _ nx nt).trans ?_
  have one := fun (n α β q : ℝ) hn hα hβ hq => root_product (r := ‖X‖ ^ 2) (s := ax X) (w := ‖v‖ ^ 2) (sq_nonneg _) (ax_nonneg X) (ax_le X) (sq_nonneg _) (n := n) (α := α) (β := β) (q := q) hn hα hβ hq
  simp_rw [tq_eq]
  rw [Fin.sum_univ_four]
  have h0 := one 6 486 0 (50922 / 1000) (by norm_num) (by norm_num) le_rfl (by norm_num)
  have h1 := one 2 50 32 (9798 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := one 6 438 96 (4899 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := one 2 2 128 (5656 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine (add_le_add (add_le_add (add_le_add h0 h1) h2) h3).trans_eq ?_
  unfold aff; ring

/-! ### Integration. -/

theorem mean_aff {ε : ℝ} (hε : 0 < ε) (f : SmoothCore 2) (hm : OriginalRegulatedNinthAxisMoment ε f) :
    Integrable (fun X : Boson 2 => regulatedHardyWeight ε X ^ 2 * (aff (‖X‖ ^ 2) (ax X) / 112) * ‖f X‖ ^ 2) ∧ ∫ X : Boson 2, regulatedHardyWeight ε X ^ 2 * (aff (‖X‖ ^ 2) (ax X) / 112) * ‖f X‖ ^ 2 = cap2 * radial ε f := by
  have cw : Continuous (regulatedHardyWeight ε) := (regulatedHardyWeight_contDiff hε).continuous
  have i1 : Integrable fun x : Boson 2 => regulatedHardyWeight ε x ^ 2 * ‖x‖ ^ 2 * ‖f x‖ ^ 2 := weighted_core_square_integrable _ ((cw.pow 2).mul (continuous_norm.pow 2)) f
  have i2 : Integrable fun x : Boson 2 => regulatedHardyWeight ε x ^ 2 * ax x * ‖f x‖ ^ 2 :=
    weighted_core_square_integrable _ ((cw.pow 2).mul (continuous_finsetSum univ fun A _ => (PiLp.continuous_apply 2 (fun _ : SpaceIndex × ColorIndex 2 => ℝ) (8, A)).pow 2)) f
  have e : (fun X : Boson 2 => regulatedHardyWeight ε X ^ 2 * (aff (‖X‖ ^ 2) (ax X) / 112) * ‖f X‖ ^ 2) = fun X => aff 1 0 / 112 * (regulatedHardyWeight ε X ^ 2 * ‖X‖ ^ 2 * ‖f X‖ ^ 2) + (aff 1 1 - aff 1 0) / 112 * (regulatedHardyWeight ε X ^ 2 * ax X * ‖f X‖ ^ 2) :=
    funext fun X => by rw [aff_eq]; ring
  have hm' : ∫ X : Boson 2, regulatedHardyWeight ε X ^ 2 * ax X * ‖f X‖ ^ 2 = radial ε f / 9 := hm
  rw [e]
  refine ⟨(i1.const_mul _).add (i2.const_mul _), ?_⟩
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, hm']
  unfold cap2 radial; ring

/-- **The cutoff correction**, with the ninth-axis moment only. -/
theorem cutoff_le2 {ε : ℝ} (hε : 0 < ε) (f : SmoothCore 2) (hm : OriginalRegulatedNinthAxisMoment ε f) : |cutoffValue pairedAlgebraData ε f| ≤ cap2 * radial ε f := by
  let F : Boson 2 → ℂ := fun X => ∑ a, inner ℂ (originalRegulatedWeightedXi pairedAlgebraData hε a f X) (originalRegulatedWeightedTau pairedAlgebraData hε a f X)
  have e1 : ∑ a, inner ℂ (coreToL2 (originalRegulatedWeightedXi pairedAlgebraData hε a f)) (coreToL2 (originalRegulatedWeightedTau pairedAlgebraData hε a f)) = ∫ X, F X := by
    simp_rw [coreToL2_inner]
    exact (integral_finsetSum _ fun a _ => coreInner_integrable _ _).symm
  have e2 : cutoffValue pairedAlgebraData ε f = ((2 : ℂ) * (Complex.I * ∫ X, F X)).re := (congrArg Complex.re (originalRegulatedCutoffCorrection_integral pairedAlgebraData hε f)).trans (by rw [e1])
  have b : ∀ X, ‖F X‖ ≤ 1 / 2 * (regulatedHardyWeight ε X ^ 2 * (aff (‖X‖ ^ 2) (ax X) / 112) * ‖f X‖ ^ 2) := fun X => by
    have h1 : F X = ((regulatedHardyWeight ε X ^ 2 : ℝ) : ℂ) * ∑ a, inner ℂ (originalHardyXi pairedAlgebraData a X (f X)) ((∑ t : Fin 4, originalHardyTau pairedAlgebraData (planeLeft t) (planeRight t) a X) (f X)) := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      have k1 := originalRegulatedWeightedXi_apply pairedAlgebraData hε a f X
      have k2 : originalRegulatedWeightedTau pairedAlgebraData hε a f X = (regulatedHardyWeight ε X : ℂ) • (∑ t : Fin 4, originalHardyTau pairedAlgebraData (planeLeft t) (planeRight t) a X) (f X) := by rw [← originalFourPlaneTauCore_apply]; rfl
      rw [k1, k2, inner_smul_left, inner_smul_right, Complex.conj_ofReal]; push_cast; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (point_le2 X (f X)) (sq_nonneg _)).trans_eq (by ring)
  obtain ⟨i, m⟩ := mean_aff hε f hm
  have h2 : ‖∫ X, F X‖ ≤ 1 / 2 * (cap2 * radial ε f) := by
    refine (norm_integral_le_of_norm_le (i.const_mul (1 / 2)) (Filter.Eventually.of_forall b)).trans ?_
    rw [integral_const_mul, m]
  have h3 := Complex.abs_re_le_norm ((2 : ℂ) * (Complex.I * ∫ X, F X))
  rw [← e2, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_ofNat] at h3
  linarith

attribute [local irreducible] fourPlaneHighestSpinor

/-- **The regulated estimate for each column**, constant `23/10`. -/
theorem column_hardy2 {ε : ℝ} (hε : 0 < ε) (φ : SpinIndex → pairedGaugeData.invariantCore) (hc : PairedSmoothColumnIntertwines (fun b => (φ b).val)) (a : SpinIndex) :
    ‖originalReciprocalFullL2CLM hε (coreToL2 (φ a).val)‖ ^ 2 ≤ 23 / 10 * ‖coreToL2 (pairedAlgebraData.charge a (φ a).val)‖ ^ 2 := by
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
  have h : massValue hε (top φ).val ≤ 23 / 10 * pairedAlgebraData.coreForm (top φ).val := absorb2 (sq_nonneg _) (pairedAlgebraData.coreForm_nonneg _) hmix
  unfold massValue at h
  rw [top_val, pairedReciprocal_column_norm_sq hε _ hc fourPlaneHighestSpinor a, pairedCoreForm_column _ hc fourPlaneHighestSpinor a, mul_left_comm (23 / 10 : ℝ)] at h
  exact ((mul_le_mul_iff_right₀ hpos).mp h).trans_eq (congrArg ((23 / 10 : ℝ) * ·) (FCP.BFSSCSQE0.originalBasisEnergy a (φ a)).symm)

/-- **`ColumnBound (23/10)`.** -/
theorem column_bound : AngularEndpoint.ColumnBound (23 / 10) := ⟨fun _ hε φ hc a => column_hardy2 hε φ hc a⟩

#print axioms cap2_lt
#print axioms point_le2
#print axioms cutoff_le2
#print axioms column_bound
end
end FCP.SharpHardy
