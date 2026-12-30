import ProjectedHardy
import AngularScalar
import AxisAverage

/-! LOCAL CANDIDATE, not qualified. **The regulated Hardy estimate with the rank-three angular constant `K < 7/3`** on gauge-invariant covariant smooth columns.

The cutoff correction is bounded at each point of configuration space, in the three groups of the charge index, by `w² r² h(y) ‖f‖²`, where `y` is the share of the axis 8. The profile `h` is replaced by a rational cubic (`AngularScalar.profile_le`),
whose average is computed from the first three moments of `AxisAverage` and the rank bound `AngularScalar.rank_three`. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.AngularHardy
noncomputable section
open MeasureTheory Finset OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.GroupedPairing FCP.ChargeProjectors FCP.ProjectedNorms FCP.ProjectedHardy FCP.AngularScalar FCP.AxisAverage
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction FCP.BFSSP3AuxR0AOriginalRadialScalar FCP.BFSSP3AuxHardyG5OriginalPotentialTauCAR FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic FCP.BFSSP3AuxHardyX0OriginalXiNormAndCutoff
open FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD37 FCP.BFSSP3AuxHardyG18HBD38 FCP.BFSSP3AuxHardyG18HBD39 FCP.BFSSP3AuxHardyG18HBD40 FCP.BFSSP3AuxHardyG18HBD41
open FCP.BFSSP3AuxHardyG18HBD46 FCP.BFSSP3AuxHardyG18HBD59 FCP.BFSSP3AuxHardyG18HBD60NamedScalarInputs FCP.BFSSP3AuxHardyG18HBD60NamedMixedEstimate
open FCP.BFSSP3AuxHardyG18HBD67A FCP.BFSSP3AuxHardyG18HBD67B FCP.BFSSP3AuxHardyG18HBD68B FCP.BFSSP3AuxHardyG18HBD68C

/-! ### The cutoff term at a point. -/

/-- `d_g ((1 − y) a_g + y b_g)`. -/
theorem table (y : ℝ) : ∑ g, √((d g : ℝ) * ((mo g 0 : ℝ) - ((mo g 0 : ℝ) - mo g 8) * y)) = √(2916 * (1 - y)) + √(3904 - 2880 * y) + √(4 + 252 * y) := by
  rw [Fin.sum_univ_three]
  congr 1; · congr 1
             · congr 1; norm_num [d, mo]; ring
             · congr 1; norm_num [d, mo]; ring
  · congr 1; norm_num [d, mo]; ring

/-- **The pointwise bound** of the pairing of the two lists. -/
theorem point_le (X : Boson 2) (v : Fermion 2) :
    ‖∑ a, inner ℂ (originalHardyXi pairedAlgebraData a X v) ((∑ t : Fin 4, originalHardyTau pairedAlgebraData (planeLeft t) (planeRight t) a X) v)‖ ≤ cubic (y e8 X) / 224 * ‖X‖ ^ 2 * ‖v‖ ^ 2 := by
  have h8 : ∑ A : ColorIndex 2, X (8, A) ^ 2 = y e8 X * ‖X‖ ^ 2 := by
    rw [← s_e8]; unfold y
    rcases (sq_nonneg ‖X‖).eq_or_lt with h | h
    · have := s_le e8 X; rw [← h, mul_zero] at this; rw [← h, mul_zero]; exact le_antisymm this (s_nonneg _ _)
    · rw [div_mul_cancel₀ _ h.ne']
  have hy1 : y e8 X ≤ 1 := (y_le e8 X).trans_eq (by unfold e8; simp)
  have hp := pairing_le P P_symm P_idem P_sum (fun a => originalHardyXi pairedAlgebraData a X v) (fun a => (∑ t : Fin 4, originalHardyTau pairedAlgebraData (planeLeft t) (planeRight t) a X) v)
    (fun g => (d g : ℝ) / 2 * ‖X‖ ^ 2 * ‖v‖ ^ 2) (fun g => ((mo g 0 : ℝ) - ((mo g 0 : ℝ) - mo g 8) * y e8 X) / (2 * 112 ^ 2) * ‖X‖ ^ 2 * ‖v‖ ^ 2)
    (fun g => ((xi_point pairedAlgebraData (P g) X v).trans (by rw [P_sq])).le) (fun g => ((tau_point g X v).trans (by rw [h8]; ring)).le)
  refine hp.trans ?_
  have e : ∀ g, √((d g : ℝ) / 2 * ‖X‖ ^ 2 * ‖v‖ ^ 2) * √(((mo g 0 : ℝ) - ((mo g 0 : ℝ) - mo g 8) * y e8 X) / (2 * 112 ^ 2) * ‖X‖ ^ 2 * ‖v‖ ^ 2) = √((d g : ℝ) * ((mo g 0 : ℝ) - ((mo g 0 : ℝ) - mo g 8) * y e8 X)) * (‖X‖ ^ 2 * ‖v‖ ^ 2 / 224) := fun g => by
    have hd := d_nonneg g
    have hn : 0 ≤ ‖X‖ ^ 2 * ‖v‖ ^ 2 / 224 := by positivity
    rw [← Real.sqrt_mul (by positivity)]
    conv_rhs => rw [← Real.sqrt_sq hn, ← Real.sqrt_mul' _ (sq_nonneg _)]
    congr 1; ring
  simp_rw [e]
  rw [← sum_mul, table]
  calc _ ≤ cubic (y e8 X) * (‖X‖ ^ 2 * ‖v‖ ^ 2 / 224) := mul_le_mul_of_nonneg_right (profile_le (y_nonneg _ _) hy1) (by positivity)
    _ = _ := by ring

/-! ### The averaged cubic. -/

/-- The weight `w² r²`. -/
def gw (ε : ℝ) (X : Boson 2) : ℝ := regulatedHardyWeight ε X ^ 2 * ‖X‖ ^ 2

theorem weight_eq (ε : ℝ) (X : Boson 2) : regulatedHardyWeight ε X = (‖X‖ ^ 2 + ε ^ 2)⁻¹ := by rw [regulatedHardyWeight, originalRadialWeight_sq]

theorem gw_radial {ε : ℝ} (hε : 0 < ε) : Radial (gw ε) (ε ^ 2)⁻¹ where
  meas := (((regulatedHardyWeight_contDiff hε).continuous.pow 2).mul (continuous_norm.pow 2)).measurable
  pos X := by unfold gw; positivity
  le X := by
    unfold gw; rw [weight_eq]
    have h : 0 < ‖X‖ ^ 2 + ε ^ 2 := by positivity
    have h1 : ((‖X‖ ^ 2 + ε ^ 2)⁻¹) ^ 2 * ‖X‖ ^ 2 ≤ ((‖X‖ ^ 2 + ε ^ 2)⁻¹) ^ 2 * (‖X‖ ^ 2 + ε ^ 2) := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ε]) (sq_nonneg _)
    have h2 : ((‖X‖ ^ 2 + ε ^ 2)⁻¹) ^ 2 * (‖X‖ ^ 2 + ε ^ 2) = (‖X‖ ^ 2 + ε ^ 2)⁻¹ := by field_simp
    exact h1.trans (h2.le.trans (inv_anti₀ (by positivity) (by linarith [sq_nonneg ‖X‖])))
  inv R X := by unfold gw; rw [weight_eq, weight_eq, LinearIsometryEquiv.norm_map]

theorem radial_eq (ε : ℝ) (f : SmoothCore 2) : radial ε f = ∫ X, gw ε X * ‖f X‖ ^ 2 := rfl

/-- The invariants as sums. -/
theorem T2_sum (G : Fin 9 → Fin 9 → ℝ) (h : ∑ i, G i i = 1) : ∑ i, ∑ j, T2 G i j = 1 + 2 * ∑ i, ∑ j, G i j ^ 2 := by
  unfold T2
  simp_rw [sum_add_distrib, ← mul_sum, ← sum_mul, h]; ring

theorem T3_sum (G : Fin 9 → Fin 9 → ℝ) (h : ∑ i, G i i = 1) : ∑ i, ∑ j, ∑ k, T3 G i j k = 1 + 6 * ∑ i, ∑ j, G i j ^ 2 + 8 * ∑ i, ∑ j, ∑ k, G i j * G j k * G k i := by
  have h1 : ∑ i, ∑ j, ∑ k, G i i * G j j * G k k = 1 := by simp_rw [← mul_sum, h, mul_one, ← mul_sum, h, mul_one, h]
  have h2 : ∑ i, ∑ j, ∑ k, G i i * G j k ^ 2 = ∑ i, ∑ j, G i j ^ 2 := by simp_rw [← mul_sum]; rw [← sum_mul, h, one_mul]
  have h3 : ∑ i, ∑ j, ∑ k, G j j * G i k ^ 2 = ∑ i, ∑ j, G i j ^ 2 := sum_congr rfl fun i _ => by simp_rw [← mul_sum]; rw [← sum_mul, h, one_mul]
  have h4 : ∑ i, ∑ j, ∑ k, G k k * G i j ^ 2 = ∑ i, ∑ j, G i j ^ 2 := sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [← sum_mul, h, one_mul]
  have e : ∀ a b p q r : Fin 9 → Fin 9 → Fin 9 → ℝ, ∑ i, ∑ j, ∑ k, (a i j k + 2 * (b i j k + p i j k + q i j k) + 8 * r i j k) = ∑ i, ∑ j, ∑ k, a i j k + 2 * (∑ i, ∑ j, ∑ k, b i j k + ∑ i, ∑ j, ∑ k, p i j k + ∑ i, ∑ j, ∑ k, q i j k) + 8 * ∑ i, ∑ j, ∑ k, r i j k := fun a b p q r => by
    simp only [sum_add_distrib, ← mul_sum]
  refine (e (fun i j k => G i i * G j j * G k k) (fun i j k => G i i * G j k ^ 2) (fun i j k => G j j * G i k ^ 2) (fun i j k => G k k * G i j ^ 2) fun i j k => G i j * G j k * G k i).trans ?_
  rw [h1, h2, h3, h4]; ring

variable {η : SpinIndex → SmoothCore 2} (hc : PairedSmoothColumnIntertwines η)
include hc

omit hc in
theorem lin4 {F G H I : Boson 2 → ℝ} (hF : Integrable F) (hG : Integrable G) (hH : Integrable H) (hI : Integrable I) (a b p q : ℝ) : ∫ X, ((a * F X + b * G X) + (p * H X + q * I X)) = (a * ∫ X, F X) + (b * ∫ X, G X) + ((p * ∫ X, H X) + q * ∫ X, I X) := by
  have h1 : Integrable fun X => a * F X + b * G X := (hF.const_mul a).add (hG.const_mul b)
  have h2 : Integrable fun X => p * H X + q * I X := (hH.const_mul p).add (hI.const_mul q)
  rw [integral_add h1 h2, integral_add (hF.const_mul a) (hG.const_mul b), integral_add (hH.const_mul p) (hI.const_mul q), integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]

/-- **The average of the cubic** over a covariant column. -/
theorem cubic_average {ε : ℝ} (hε : 0 < ε) (v : SpinIndex → ℂ) : ∫ X, gw ε X * (cubic (y e8 X) / 112) * ‖comb η v X‖ ^ 2 ≤ cap * radial ε (comb η v) := by
  have hg := gw_radial hε
  have i : ∀ k, Integrable fun X => gw ε X * y e8 X ^ k * ‖comb η v X‖ ^ 2 := fun k => J_integrable (φ_meas hg e8 k) (fun X => by rw [abs_of_nonneg (φ_nonneg hg e8 k X)]; exact φ_le hg e8 k X) _
  have i0 : Integrable fun X => gw ε X * ‖comb η v X‖ ^ 2 := (i 0).congr (Filter.Eventually.of_forall fun X => by simp)
  obtain ⟨j1, m1⟩ := first hc hg v
  obtain ⟨j2, m2⟩ := second hc hg v
  obtain ⟨j3, m3⟩ := third hc hg v
  -- the trace is one off the origin
  have tr : ∀ X : Boson 2, ‖X‖ ≠ 0 → ∑ i, Γ X i i = 1 := fun X h => by
    have h2 : ‖X‖ ^ 2 ≠ 0 := pow_ne_zero 2 h
    have : ∑ i, Γ X i i = (∑ i, ∑ A : ColorIndex 2, X (i, A) ^ 2) / ‖X‖ ^ 2 := by
      unfold Γ; rw [sum_div]
      exact sum_congr rfl fun i _ => by rw [sum_div]; exact sum_congr rfl fun A _ => by rw [div_mul_div_comm, ← pow_two, ← pow_two]
    rw [this, ← norm_eq, div_self h2]
  have n1 : 9 * J (φ (gw ε) e8 1) (comb η v) = radial ε (comb η v) := by
    rw [← m1, radial_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    by_cases h : ‖X‖ = 0
    · simp [gw, h]
    · simp only [tr X h, mul_one]
  -- the second and third moments against their value at rank three
  have n2 : c2 * J (φ (gw ε) e8 2) (comb η v) + c3 * J (φ (gw ε) e8 3) (comb η v) ≤ (c2 * (5 / 297) + c3 * (35 / 11583)) * radial ε (comb η v) := by
    have e : c2 * J (φ (gw ε) e8 2) (comb η v) + c3 * J (φ (gw ε) e8 3) (comb η v) = ∫ X, (c2 / 99 * (gw ε X * (∑ i, ∑ j, T2 (Γ X) i j) * ‖comb η v X‖ ^ 2) + c3 / 1287 * (gw ε X * (∑ i, ∑ j, ∑ k, T3 (Γ X) i j k) * ‖comb η v X‖ ^ 2)) := by
      rw [integral_add (j2.const_mul _) (j3.const_mul _), integral_const_mul, integral_const_mul, m2, m3]; ring
    rw [e, radial_eq, ← integral_const_mul]
    refine integral_mono ((j2.const_mul _).add (j3.const_mul _)) (i0.const_mul _) fun X => ?_
    by_cases h : ‖X‖ = 0
    · simp [gw, h]
    have hr := rank_three (fun (i : Fin 9) (A : Fin 3) => X (i, A) / ‖X‖) (by
      rw [← tr X h]; exact sum_congr rfl fun i _ => sum_congr rfl fun A _ => pow_two _)
    have hG : Gm (fun (i : Fin 9) (A : Fin 3) => X (i, A) / ‖X‖) = Γ X := rfl
    rw [hG, ← T2_sum _ (tr X h), ← T3_sum _ (tr X h)] at hr
    have hw : 0 ≤ gw ε X * ‖comb η v X‖ ^ 2 := mul_nonneg (hg.pos X) (sq_nonneg _)
    calc _ = (c2 * ((∑ i, ∑ j, T2 (Γ X) i j) / 99) + c3 * ((∑ i, ∑ j, ∑ k, T3 (Γ X) i j k) / 1287)) * (gw ε X * ‖comb η v X‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hr hw
  have e : ∫ X, gw ε X * (cubic (y e8 X) / 112) * ‖comb η v X‖ ^ 2 = c0 * radial ε (comb η v) + c1 * J (φ (gw ε) e8 1) (comb η v) + (c2 * J (φ (gw ε) e8 2) (comb η v) + c3 * J (φ (gw ε) e8 3) (comb η v)) := by
    have e1 : (fun X => gw ε X * (cubic (y e8 X) / 112) * ‖comb η v X‖ ^ 2) = fun X => (c0 * (gw ε X * ‖comb η v X‖ ^ 2) + c1 * (gw ε X * y e8 X ^ 1 * ‖comb η v X‖ ^ 2)) + (c2 * (gw ε X * y e8 X ^ 2 * ‖comb η v X‖ ^ 2) + c3 * (gw ε X * y e8 X ^ 3 * ‖comb η v X‖ ^ 2)) :=
      funext fun X => by rw [cubic_eq]; ring
    rw [e1]; exact lin4 i0 (i 1) (i 2) (i 3) c0 c1 c2 c3
  have r : cap * radial ε (comb η v) = c0 * radial ε (comb η v) + c1 * (radial ε (comb η v) / 9) + (c2 * (5 / 297) + c3 * (35 / 11583)) * radial ε (comb η v) := by unfold cap; ring
  have n3 : J (φ (gw ε) e8 1) (comb η v) = radial ε (comb η v) / 9 := by linarith
  rw [e, r, n3]; linarith
omit hc

/-! ### The estimate. -/

/-- The charge pairing, with the three-group bound of `ProjectedHardy`. -/
theorem charge_part {ε : ℝ} (hε : 0 < ε) (f : pairedGaugeData.invariantCore) (hm : OriginalRegulatedNinthAxisMoment ε f.val) : diagonalValue pairedAlgebraData ε f.val ≤ 2 * S * √(pairedAlgebraData.coreForm f.val * massValue hε f.val) := by
  have he := pairedAlgebraData.coreForm_nonneg f.val
  have b1 := pairing_le P P_symm P_idem P_sum (fun α => coreToL2 (pairedAlgebraData.charge α f.val)) (fun α => coreToL2 (originalRegulatedWeightedTau pairedAlgebraData hε α f.val)) (fun g => 1 * d g * pairedAlgebraData.coreForm f.val) (fun g => q g * radial ε f.val)
    (fun g => ((charge_norm (P g) f).trans (by rw [P_sq, one_mul])).le) (fun g => (tau_norm g hε f.val hm).le)
  rw [grouped_sum zero_le_one he, Real.sqrt_one, one_mul] at b1
  have h := (originalRegulatedWeightedAnticommutator_diagonal_re pairedAlgebraData hε f.val)
  have h2 := (Complex.re_le_norm _).trans (b1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (radial_le hε f.val) he)) S_pos.le))
  rw [Complex.re_sum] at h2
  exact (le_of_eq h).trans (by unfold massValue; linarith)

/-- **The cutoff correction** for a combination of a covariant column. -/
theorem cutoff_le {η : SpinIndex → SmoothCore 2} (hc : PairedSmoothColumnIntertwines η) {ε : ℝ} (hε : 0 < ε) (v : SpinIndex → ℂ) : |cutoffValue pairedAlgebraData ε (comb η v)| ≤ cap * radial ε (comb η v) := by
  let f := comb η v
  let F : Boson 2 → ℂ := fun X => ∑ a, inner ℂ (originalRegulatedWeightedXi pairedAlgebraData hε a f X) (originalRegulatedWeightedTau pairedAlgebraData hε a f X)
  have e1 : ∑ a, inner ℂ (coreToL2 (originalRegulatedWeightedXi pairedAlgebraData hε a f)) (coreToL2 (originalRegulatedWeightedTau pairedAlgebraData hε a f)) = ∫ X, F X := by
    simp_rw [coreToL2_inner]
    exact (integral_finsetSum _ fun a _ => coreInner_integrable _ _).symm
  have e2 : cutoffValue pairedAlgebraData ε f = ((2 : ℂ) * (Complex.I * ∫ X, F X)).re := (congrArg Complex.re (originalRegulatedCutoffCorrection_integral pairedAlgebraData hε f)).trans (by rw [e1])
  have b : ∀ X, ‖F X‖ ≤ 1 / 2 * (gw ε X * (cubic (y e8 X) / 112) * ‖f X‖ ^ 2) := fun X => by
    have h1 : F X = ((regulatedHardyWeight ε X ^ 2 : ℝ) : ℂ) * ∑ a, inner ℂ (originalHardyXi pairedAlgebraData a X (f X)) ((∑ t : Fin 4, originalHardyTau pairedAlgebraData (planeLeft t) (planeRight t) a X) (f X)) := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      have k1 := originalRegulatedWeightedXi_apply pairedAlgebraData hε a f X
      have k2 : originalRegulatedWeightedTau pairedAlgebraData hε a f X = (regulatedHardyWeight ε X : ℂ) • (∑ t : Fin 4, originalHardyTau pairedAlgebraData (planeLeft t) (planeRight t) a X) (f X) := by rw [← originalFourPlaneTauCore_apply]; rfl
      rw [k1, k2, inner_smul_left, inner_smul_right, Complex.conj_ofReal]; push_cast; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (point_le X (f X)) (sq_nonneg _)).trans_eq (by unfold gw; ring)
  have i : Integrable fun X => gw ε X * (cubic (y e8 X) / 112) * ‖f X‖ ^ 2 := by
    have hg := gw_radial hε
    have k : ∀ k, Integrable fun X => gw ε X * y e8 X ^ k * ‖f X‖ ^ 2 := fun k => J_integrable (φ_meas hg e8 k) (fun X => by rw [abs_of_nonneg (φ_nonneg hg e8 k X)]; exact φ_le hg e8 k X) _
    refine ((((k 0).const_mul c0).add ((k 1).const_mul c1)).add (((k 2).const_mul c2).add ((k 3).const_mul c3))).congr (Filter.Eventually.of_forall fun X => ?_)
    simp only [Pi.add_apply]; rw [cubic_eq]; ring
  have h2 : ‖∫ X, F X‖ ≤ 1 / 2 * (cap * radial ε f) := by
    refine (norm_integral_le_of_norm_le (i.const_mul (1 / 2)) (Filter.Eventually.of_forall b)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (cubic_average hc hε v) (by norm_num)
  have h3 := Complex.abs_re_le_norm ((2 : ℂ) * (Complex.I * ∫ X, F X))
  rw [← e2, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_ofNat] at h3
  linarith

theorem cap_pos : 0 ≤ cap := by unfold cap c1 c0 c2 c3 cubic cub; norm_num

attribute [local irreducible] fourPlaneHighestSpinor

/-- **The mixed estimate** for the highest-spinor combination. -/
theorem top_mixed {ε : ℝ} (hε : 0 < ε) (φ : SpinIndex → pairedGaugeData.invariantCore) (hc : PairedSmoothColumnIntertwines (fun b => (φ b).val)) :
    2 * massValue hε (top φ).val ≤ 2 * S * √(pairedAlgebraData.coreForm (top φ).val * massValue hε (top φ).val) + cap * massValue hε (top φ).val := by
  have hf : (top φ).val = comb (fun b => (φ b).val) fourPlaneHighestSpinor := top_val φ
  have hJ : ∀ X, originalFourPlaneGeneratorValue pairedAlgebraData (top φ).val X = (2 : ℂ) • (top φ).val X := by rw [top_val]; exact pairedHighestSpinorCore_eigen _ hc
  have hm : OriginalRegulatedNinthAxisMoment ε (top φ).val := by rw [top_val]; exact originalRegulatedNinthAxisMoment_smoothColumn_sum hε _ hc _
  have h1 := diagonalValue_eq pairedAlgebraData hε (top φ).val hJ
  have h2 := charge_part hε (top φ) hm
  have h3 : |cutoffValue pairedAlgebraData ε (top φ).val| ≤ cap * radial ε (top φ).val := by rw [hf]; exact cutoff_le hc hε _
  have h4 : cap * radial ε (top φ).val ≤ cap * massValue hε (top φ).val := mul_le_mul_of_nonneg_left (radial_le hε _) cap_pos
  linarith [neg_le_abs (cutoffValue pairedAlgebraData ε (top φ).val)]

/-- **The regulated estimate for each column.** -/
theorem column_hardy' {ε : ℝ} (hε : 0 < ε) (φ : SpinIndex → pairedGaugeData.invariantCore) (hc : PairedSmoothColumnIntertwines (fun b => (φ b).val)) (a : SpinIndex) :
    ‖originalReciprocalFullL2CLM hε (coreToL2 (φ a).val)‖ ^ 2 ≤ K * ‖coreToL2 (pairedAlgebraData.charge a (φ a).val)‖ ^ 2 := by
  have hpos : 0 < ∑ b, ‖fourPlaneHighestSpinor b‖ ^ 2 := by
    have hle := single_le_sum (f := fun b => ‖fourPlaneHighestSpinor b‖ ^ 2) (fun b _ => sq_nonneg _) (mem_univ (8 : SpinIndex))
    rw [fourPlaneHighestSpinor_coord_eight, norm_one, one_pow] at hle
    exact lt_of_lt_of_le one_pos hle
  have h : massValue hε (top φ).val ≤ K * pairedAlgebraData.coreForm (top φ).val := absorb' (sq_nonneg _) (pairedAlgebraData.coreForm_nonneg _) (top_mixed hε φ hc)
  unfold massValue at h
  rw [top_val, pairedReciprocal_column_norm_sq hε _ hc fourPlaneHighestSpinor a, pairedCoreForm_column _ hc fourPlaneHighestSpinor a, mul_left_comm K] at h
  exact ((mul_le_mul_iff_right₀ hpos).mp h).trans_eq (congrArg (K * ·) (FCP.BFSSCSQE0.originalBasisEnergy a (φ a)).symm)

#print axioms point_le
#print axioms cubic_average
#print axioms cutoff_le
#print axioms top_mixed
#print axioms column_hardy'
end
end FCP.AngularHardy
