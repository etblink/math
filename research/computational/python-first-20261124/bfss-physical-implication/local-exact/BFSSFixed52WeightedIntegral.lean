import diagnostics.Fixed52ExchangeChunks.WeightedTrial

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52WeightedIntegral
noncomputable section

open OAI OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSFixed52 FCP.BFSSFixed52ChargeOutput
open FCP.BFSSFixed52Independent FCP.BFSSFixed52WeakPairing
open FCP.BFSSFixed52NativeEnergy FCP.BFSSFixed52WeightedTrial
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.BFSSSU2PhysicalDomainL6H5E8AY
open FCP.BFSSP3AuxR0AOriginalRadialScalar
open MeasureTheory Filter
open scoped BigOperators

/-- Convert the genuine L2 norm to a literal representative integral. -/
theorem hilbert_sq_integral {N : ℕ} (v : FullL2 N) (f : Boson N → Fermion N)
    (h : (v : Boson N → Fermion N) =ᵐ[volume] f) :
    ‖v‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have hi : ((‖v‖ : ℂ) ^ 2) = ∫ x, inner ℂ (v x) (v x) :=
    (inner_self_eq_norm_sq_to_K v).symm.trans (L2.inner_def v v)
  simp only [inner_self_eq_norm_sq_to_K] at hi
  have he : (∫ x : Boson N, ((‖v x‖ : ℂ) ^ 2)) =
      ∫ x : Boson N, ((‖f x‖ : ℂ) ^ 2) := by
    apply integral_congr_ae
    filter_upwards [h] with x hx
    rw [hx]
  rw [he] at hi
  simp only [← Complex.ofReal_pow, integral_complex_ofReal] at hi
  exact_mod_cast hi

theorem weightedChargeField_norm_sq (M : AlgebraData 2) (a : SpinIndex) (v : Fermion 2)
    {ε : ℝ} (hε : 0 < ε) (x : Boson 2) :
    ‖weightedChargeField M a v ε x‖ ^ 2 =
      (‖x‖ ^ 2 + ε ^ 2) * ‖ordinaryChargeField M a (originalGaussianTrial M v) x‖ ^ 2 := by
  unfold weightedChargeField
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (originalRadialWeight_pos hε x), originalRadialWeight_sq]

theorem charge_sq_integrable (M : AlgebraData 2) (a : SpinIndex) (v : Fermion 2) :
    Integrable (fun x : Boson 2 =>
      ‖ordinaryChargeField M a (originalGaussianTrial M v) x‖ ^ 2) volume := by
  have h := originalGaussianTrial_charge_memLp M a v
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

theorem radial_charge_sq_integrable (M : AlgebraData 2) (a : SpinIndex) (v : Fermion 2) :
    Integrable (fun x : Boson 2 =>
      ‖x‖ ^ 2 * ‖ordinaryChargeField M a (originalGaussianTrial M v) x‖ ^ 2) volume := by
  let q := ordinaryChargeField M a (originalGaussianTrial M v)
  have h := weightedChargeField_memLp M a v (show 0 < (1 : ℝ) by norm_num)
  have hw := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hq := originalGaussianTrial_charge_memLp M a v
  apply hw.mono' ((continuous_norm.pow 2).aestronglyMeasurable.mul
    (hq.aestronglyMeasurable.norm.pow 2))
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    weightedChargeField_norm_sq M a v (show 0 < (1 : ℝ) by norm_num)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg (1 : ℝ))) (sq_nonneg (‖q x‖))

theorem weightedChargeL2_sq_integral_split (M : AlgebraData 2) (a : SpinIndex) (v : Fermion 2)
    {ε : ℝ} (hε : 0 < ε) :
    ‖weightedChargeL2 M a v hε‖ ^ 2 =
      (∫ x : Boson 2, ‖x‖ ^ 2 * ‖ordinaryChargeField M a (originalGaussianTrial M v) x‖ ^ 2) +
        ε ^ 2 * (∫ x : Boson 2, ‖ordinaryChargeField M a (originalGaussianTrial M v) x‖ ^ 2) := by
  rw [hilbert_sq_integral (weightedChargeL2 M a v hε) (weightedChargeField M a v ε)
    (weightedChargeField_memLp M a v hε).coeFn_toLp]
  simp only [weightedChargeField_norm_sq M a v hε, add_mul]
  rw [integral_add (radial_charge_sq_integrable M a v) ((charge_sq_integrable M a v).const_mul (ε ^ 2)),
    integral_const_mul]

attribute [local irreducible] pairedAlgebraData originalFixed52HilbertTrial normalizedFixed52HilbertTrial

def literalMass : ℝ :=
  ∫ x : Boson 2, ‖originalGaussianTrial pairedAlgebraData originalFixed52Seed x‖ ^ 2

def literalH : ℝ :=
  (1 / 16 : ℝ) * ∑ a : SpinIndex, ∫ x : Boson 2,
    ‖ordinaryChargeField pairedAlgebraData a (originalGaussianTrial pairedAlgebraData originalFixed52Seed) x‖ ^ 2

def literalA : ℝ :=
  (1 / 16 : ℝ) * ∑ a : SpinIndex, ∫ x : Boson 2,
    ‖x‖ ^ 2 * ‖ordinaryChargeField pairedAlgebraData a (originalGaussianTrial pairedAlgebraData originalFixed52Seed) x‖ ^ 2

theorem literalMass_eq :
    ‖originalFixed52HilbertTrial‖ ^ 2 = literalMass :=
  hilbert_sq_integral _ _ original_fixed52_hilbert_representative

theorem literalMass_pos : 0 < literalMass :=
  literalMass_eq ▸ original_fixed52_hilbert_mass_pos

theorem ordinaryChargeL2_sq_integral (a : SpinIndex) :
    ‖fixed52ChargeL2 a‖ ^ 2 = ∫ x : Boson 2,
      ‖ordinaryChargeField pairedAlgebraData a (originalGaussianTrial pairedAlgebraData originalFixed52Seed) x‖ ^ 2 :=
  hilbert_sq_integral _ _ (originalGaussianTrialChargeL2_ae pairedAlgebraData a originalFixed52Seed)

theorem normalized_native_energy_integral :
    normalizedNativeEnergy = literalH / literalMass := by
  rw [normalized_native_energy_quotient, literalMass_eq]
  simp only [ordinaryChargeL2_sq_integral, literalH]

private theorem weighted_sum_scale {N : ℕ} (v : FullL2 N) (q : SpinIndex → FullL2 N) :
    (∑ a : SpinIndex, ‖‖v‖⁻¹ • q a‖ ^ 2) / 16 =
      ((1 / 16 : ℝ) * ∑ a : SpinIndex, ‖q a‖ ^ 2) / ‖v‖ ^ 2 := by
  simp only [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), mul_pow, inv_pow,
    ← Finset.mul_sum, div_eq_mul_inv]
  ring

theorem normalized_weighted_energy_quotient {ε : ℝ} (hε : 0 < ε) :
    ‖normalizedWeightedOutput hε‖ ^ 2 / 16 =
      ((1 / 16 : ℝ) * ∑ a : SpinIndex,
        ‖weightedChargeL2 pairedAlgebraData a originalFixed52Seed hε‖ ^ 2) /
      ‖originalFixed52HilbertTrial‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ a : SpinIndex,
    ‖‖originalFixed52HilbertTrial‖⁻¹ • weightedChargeL2 pairedAlgebraData a originalFixed52Seed hε‖ ^ 2) / 16 = _
  exact weighted_sum_scale originalFixed52HilbertTrial _

theorem normalized_weighted_energy_integral {ε : ℝ} (hε : 0 < ε) :
    ‖normalizedWeightedOutput hε‖ ^ 2 / 16 = (literalA + ε ^ 2 * literalH) / literalMass := by
  rw [normalized_weighted_energy_quotient hε, literalMass_eq]
  simp only [weightedChargeL2_sq_integral_split pairedAlgebraData _ originalFixed52Seed hε,
    Finset.sum_add_distrib, ← Finset.mul_sum, literalA, literalH]
  ring

theorem fixed52_quarter_energy_iff :
    ‖normalizedWeightedOutput (show 0 < (1 / 4 : ℝ) by norm_num)‖ ^ 2 / 16 < 25 / 66 ↔
      66 * (literalA + literalH / 16) < 25 * literalMass := by
  rw [normalized_weighted_energy_integral]
  rw [div_lt_iff₀ literalMass_pos]
  constructor <;> intro h <;> linarith

#print axioms hilbert_sq_integral
#print axioms weightedChargeField_norm_sq
#print axioms charge_sq_integrable
#print axioms radial_charge_sq_integrable
#print axioms weightedChargeL2_sq_integral_split
#print axioms literalMass_eq
#print axioms literalMass_pos
#print axioms ordinaryChargeL2_sq_integral
#print axioms normalized_native_energy_integral
#print axioms normalized_weighted_energy_quotient
#print axioms normalized_weighted_energy_integral
#print axioms fixed52_quarter_energy_iff

end
end FCP.BFSSFixed52WeightedIntegral
