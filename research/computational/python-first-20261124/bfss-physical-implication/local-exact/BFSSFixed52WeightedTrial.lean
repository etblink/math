import diagnostics.Fixed52ExchangeChunks.NativeEnergy
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxRADC3OriginalPhysicalWeightedChargeGraph
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxG0B0OriginalReciprocalFullL2AEMultiplication

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52WeightedTrial
noncomputable section

open OAI OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSFixed52 FCP.BFSSFixed52PolynomialDerivative
open FCP.BFSSFixed52TrialIntegrability FCP.BFSSFixed52ChargeOutput
open FCP.BFSSFixed52Independent FCP.BFSSFixed52WeakPairing
open FCP.BFSSFixed52DomainAdapter FCP.BFSSFixed52NativeEnergy
open FCP.BFSSMOLL2G0 FCP.BFSSMOLL2H0
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.BFSSSU2PhysicalDomainL6H5E8AY
open FCP.BFSSP3AuxR0AOriginalRadialScalar FCP.BFSSP3AuxR0B1OriginalReciprocalLpInfinity
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxRADC2BOriginalReciprocalHilbertOutputLift
open FCP.BFSSP3AuxRADC3OriginalPhysicalWeightedChargeGraph
open FCP.BFSSP3AuxG0B0OriginalReciprocalFullL2AEMultiplication
open MeasureTheory Filter
open scoped BigOperators

open private originalRow literalSection from OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52HilbertMass
open private radius_nonneg decay_nonneg radius_pow_le norm_pow_le_radius
  row_value_bound profile_value_bound list_hasFDerivAt from diagnostics.Fixed52ExchangeChunks.TrialIntegrability

/-- Existential polynomial-times-Gaussian envelope, independent of the Fock dimension. -/
def HasEnvelope {V : Type*} [NormedAddCommGroup V] (f : Boson 2 → V) : Prop :=
  ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * radius x ^ d * decay x

private theorem envelope_zero {V : Type*} [NormedAddCommGroup V] :
    HasEnvelope (fun _ : Boson 2 => (0 : V)) := by
  refine ⟨0,0,le_rfl,fun x => ?_⟩
  simp

private theorem envelope_add {V : Type*} [NormedAddCommGroup V] {f g : Boson 2 → V}
    (hf : HasEnvelope f) (hg : HasEnvelope g) : HasEnvelope (f + g) := by
  obtain ⟨A,d,hA,ha⟩ := hf
  obtain ⟨B,k,hB,hb⟩ := hg
  let m := max d k
  refine ⟨A+B,m,add_nonneg hA hB,fun x => ?_⟩
  have hd := radius_pow_le x d m (le_max_left _ _)
  have hk := radius_pow_le x k m (le_max_right _ _)
  change ‖f x + g x‖ ≤ _
  calc
    _ ≤ ‖f x‖ + ‖g x‖ := norm_add_le _ _
    _ ≤ A * radius x ^ d * decay x + B * radius x ^ k * decay x :=
      add_le_add (ha x) (hb x)
    _ ≤ A * radius x ^ m * decay x + B * radius x ^ m * decay x :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hA) (decay_nonneg x))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hB) (decay_nonneg x))
    _ = _ := by ring

private theorem envelope_list {V I : Type*} [NormedAddCommGroup V]
    (F : I → Boson 2 → V) (rs : List I) (h : ∀ r ∈ rs, HasEnvelope (F r)) :
    HasEnvelope (fun x => (rs.map (fun r => F r x)).sum) := by
  induction rs with
  | nil => exact envelope_zero
  | cons r rs ih =>
    change HasEnvelope (F r + fun x => (rs.map (fun j => F j x)).sum)
    exact envelope_add (h r List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem envelope_finset {V I : Type*} [NormedAddCommGroup V]
    (F : I → Boson 2 → V) (s : Finset I) (h : ∀ i ∈ s, HasEnvelope (F i)) :
    HasEnvelope (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (envelope_zero (V := V))
  | insert i s hi ih =>
    have he : (fun x => ∑ j ∈ insert i s, F j x) =
        F i + fun x => ∑ j ∈ s, F j x := by
      funext x
      simp only [Finset.sum_insert hi, Pi.add_apply]
    rw [he]
    exact envelope_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem envelope_clm {𝕜 V W : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (L : V →L[𝕜] W) {f : Boson 2 → V} (hf : HasEnvelope f) :
    HasEnvelope (fun x => L (f x)) := by
  obtain ⟨C,d,hC,hb⟩ := hf
  refine ⟨‖L‖*C,d,mul_nonneg (norm_nonneg _) hC,fun x => ?_⟩
  calc
    ‖L (f x)‖ ≤ ‖L‖ * ‖f x‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (C * radius x ^ d * decay x) :=
      mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
    _ = _ := by ring

private theorem envelope_smul {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (g : Boson 2 → 𝕜) {f : Boson 2 → V} (hf : HasEnvelope f)
    (A : ℝ) (hA : 0 ≤ A) (k : ℕ) (hg : ∀ x, ‖g x‖ ≤ A * radius x ^ k) :
    HasEnvelope (fun x => g x • f x) := by
  obtain ⟨C,d,hC,hb⟩ := hf
  refine ⟨A*C,k+d,mul_nonneg hA hC,fun x => ?_⟩
  rw [norm_smul]
  calc
    _ ≤ (A * radius x ^ k) * (C * radius x ^ d * decay x) :=
      mul_le_mul (hg x) (hb x) (norm_nonneg _) (mul_nonneg hA (pow_nonneg (radius_nonneg x) _))
    _ = _ := by rw [pow_add]; ring

theorem literalSection_envelope (M : AlgebraData 2) (v : Fermion 2) (r : Row)
    (hr : r ∈ rows) : HasEnvelope (literalSection M v r) := by
  obtain ⟨C,hC,hb⟩ := row_value_bound M v r hr
  let c : ℝ := r.coefficient
  refine ⟨|c| * C,r.polynomialDegree,mul_nonneg (abs_nonneg _) hC,fun x => ?_⟩
  change ‖(c * gaussianProfile (widths r.width) x) • originalRow M v r x‖ ≤ _
  rw [norm_smul, norm_mul, Real.norm_eq_abs c]
  calc
    _ ≤ (|c| * decay x) * (C * radius x ^ r.polynomialDegree) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (profile_value_bound r.width x) (abs_nonneg c))
        (hb x) (norm_nonneg _) (mul_nonneg (abs_nonneg c) (decay_nonneg x))
    _ = _ := by ring

theorem originalGaussianTrial_envelope (M : AlgebraData 2) (v : Fermion 2) :
    HasEnvelope (originalGaussianTrial M v) := by
  change HasEnvelope (fun x : Boson 2 => (rows.map (fun r => literalSection M v r x)).sum)
  exact envelope_list (literalSection M v) rows (fun r hr => literalSection_envelope M v r hr)

theorem originalGaussianTrial_fderiv_envelope (M : AlgebraData 2) (v : Fermion 2) :
    HasEnvelope (fderiv ℝ (originalGaussianTrial M v)) := by
  change HasEnvelope (fderiv ℝ (fun x : Boson 2 => (rows.map (fun r => literalSection M v r x)).sum))
  have he : fderiv ℝ (fun x : Boson 2 => (rows.map (fun r => literalSection M v r x)).sum) =
      (fun x => (rows.map (fun r => fderiv ℝ (literalSection M v r) x)).sum) := by
    funext x
    exact (list_hasFDerivAt (literalSection M v) rows x
      (fun r _ => (literalSection_contDiff M v r).differentiable (by norm_num) x)).fderiv
  rw [he]
  exact envelope_list (fun r => fderiv ℝ (literalSection M v r)) rows
    (fun r hr => by
      obtain ⟨C,hC,hb⟩ := literalSection_fderiv_bound M v r hr
      exact ⟨C,r.polynomialDegree+1,hC,hb⟩)

theorem kineticField_envelope (M : AlgebraData 2) (a : SpinIndex) (u : Boson 2 → Fermion 2)
    (hD : HasEnvelope (fderiv ℝ u)) : HasEnvelope (kineticField M a u) := by
  unfold kineticField
  apply envelope_finset
  intro i _
  apply envelope_finset
  intro A _
  apply envelope_finset
  intro b _
  have he := envelope_clm (ContinuousLinearMap.apply ℝ (Fermion 2)
    (EuclideanSpace.single (i,A) 1)) hD
  have ht := envelope_clm (M.theta b A) he
  let c : ℂ := -Complex.I * (M.gamma i a b : ℂ)
  exact envelope_smul (fun _ => c) ht ‖c‖ (norm_nonneg _) 0 (fun _ => by simp)

theorem potentialField_envelope (M : AlgebraData 2) (a : SpinIndex) (u : Boson 2 → Fermion 2)
    (hu : HasEnvelope u) : HasEnvelope (potentialField M a u) := by
  obtain ⟨C,d,hC,hb⟩ := hu
  obtain ⟨K,hK,hV⟩ := potentialOperator_global_bound M a
  refine ⟨K*C,2+d,mul_nonneg hK hC,fun x => ?_⟩
  calc
    ‖potentialField M a u x‖ ≤ (K * ‖x‖ ^ 2) * ‖u x‖ :=
      (potentialOperator M a x).le_of_opNorm_le (hV x) (u x)
    _ ≤ (K * radius x ^ 2) * (C * radius x ^ d * decay x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (norm_pow_le_radius x 2) hK)
        (hb x) (norm_nonneg _) (mul_nonneg hK (pow_nonneg (radius_nonneg x) _))
    _ = _ := by rw [pow_add]; ring

theorem originalGaussianTrial_charge_envelope (M : AlgebraData 2) (a : SpinIndex) (v : Fermion 2) :
    HasEnvelope (ordinaryChargeField M a (originalGaussianTrial M v)) :=
  envelope_add (kineticField_envelope M a _ (originalGaussianTrial_fderiv_envelope M v))
    (potentialField_envelope M a _ (originalGaussianTrial_envelope M v))

theorem originalRadialWeight_envelope {ε : ℝ} (hε : 0 < ε) (x : Boson 2) :
    ‖(originalRadialWeight ε x : ℂ)‖ ≤ (1+ε) * radius x := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (originalRadialWeight_pos hε x)]
  have h : originalRadialWeight ε x ≤ ‖x‖ + ε := by
    apply (sq_le_sq₀ (originalRadialWeight_pos hε x).le (add_nonneg (norm_nonneg _) hε.le)).mp
    rw [originalRadialWeight_sq]
    nlinarith [mul_nonneg (norm_nonneg x) hε.le]
  unfold radius
  nlinarith [mul_nonneg (norm_nonneg x) hε.le]

def weightedChargeField (M : AlgebraData 2) (a : SpinIndex) (v : Fermion 2) (ε : ℝ) :
    Boson 2 → Fermion 2 :=
  fun x => (originalRadialWeight ε x : ℂ) • ordinaryChargeField M a (originalGaussianTrial M v) x

theorem weightedChargeField_memLp (M : AlgebraData 2) (a : SpinIndex) (v : Fermion 2)
    {ε : ℝ} (hε : 0 < ε) : MemLp (weightedChargeField M a v ε) 2 volume := by
  have h := envelope_smul (fun x : Boson 2 => (originalRadialWeight ε x : ℂ))
    (originalGaussianTrial_charge_envelope M a v) (1+ε) (by linarith) 1
    (fun x => by simpa only [pow_one] using originalRadialWeight_envelope hε x)
  obtain ⟨C,d,hC,hb⟩ := h
  have hm : AEStronglyMeasurable (weightedChargeField M a v ε) volume :=
    (Complex.continuous_ofReal.comp (originalRadialWeight_continuous ε)).aestronglyMeasurable.smul
      (originalGaussianTrial_charge_memLp M a v).aestronglyMeasurable
  exact memLp_of_gaussian_envelope _ hm C hC d hb

def weightedChargeL2 (M : AlgebraData 2) (a : SpinIndex) (v : Fermion 2) {ε : ℝ}
    (hε : 0 < ε) : FullL2 2 :=
  (weightedChargeField_memLp M a v hε).toLp (weightedChargeField M a v ε)

theorem weightedChargeL2_reciprocal (M : AlgebraData 2) (a : SpinIndex) (v : Fermion 2)
    {ε : ℝ} (hε : 0 < ε) :
    originalReciprocalFullL2CLM hε (weightedChargeL2 M a v hε) =
      originalGaussianTrialChargeL2 M a v := by
  apply Lp.ext_iff.mpr
  filter_upwards [originalReciprocalFullL2CLM_ae_originalField hε (weightedChargeL2 M a v hε),
    (weightedChargeField_memLp M a v hε).coeFn_toLp,
    originalGaussianTrialChargeL2_ae M a v] with x hx hy hz
  change (weightedChargeL2 M a v hε : Boson 2 → Fermion 2) x =
    weightedChargeField M a v ε x at hy
  rw [hx, hy, hz]
  change (originalRadialWeight ε x : ℂ)⁻¹ •
    ((originalRadialWeight ε x : ℂ) • ordinaryChargeField M a (originalGaussianTrial M v) x) = _
  rw [smul_smul, mul_comm (originalRadialWeight ε x : ℂ)⁻¹
    (originalRadialWeight ε x : ℂ), originalRadialWeight_complex_mul_inv hε x, one_smul]

attribute [local irreducible] pairedAlgebraData originalFixed52HilbertTrial normalizedFixed52HilbertTrial

def normalizedWeightedOutput {ε : ℝ} (hε : 0 < ε) : PiLp 2 (fun _ : SpinIndex => FullL2 2) :=
  (originalMinimalHilbertOutputEquiv (N := 2)).symm
    (fun a => ‖originalFixed52HilbertTrial‖⁻¹ • weightedChargeL2 pairedAlgebraData a originalFixed52Seed hε)

private theorem reciprocal_real_smul {ε : ℝ} (hε : 0 < ε) (c : ℝ) (v : FullL2 2) :
    originalReciprocalFullL2CLM hε (c • v) = c • originalReciprocalFullL2CLM hε v :=
  ((originalReciprocalFullL2CLM hε).restrictScalars ℝ).map_smul c v

theorem normalizedWeightedOutput_reciprocal {ε : ℝ} (hε : 0 < ε) :
    originalReciprocalHilbertOutputCLM hε (normalizedWeightedOutput hε) =
      originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData normalizedNativeInput := by
  apply (originalMinimalHilbertOutputEquiv (N := 2)).injective
  funext a
  rw [originalReciprocalHilbertOutputCLM_coordinate hε]
  change originalReciprocalFullL2CLM hε
    (‖originalFixed52HilbertTrial‖⁻¹ • weightedChargeL2 pairedAlgebraData a originalFixed52Seed hε) =
      originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData normalizedNativeInput a
  rw [reciprocal_real_smul, weightedChargeL2_reciprocal, normalized_native_component,
    normalizedFixed52ChargeL2, fixed52ChargeL2]

theorem normalized_weighted_graph {ε : ℝ} (hε : 0 < ε) :
    (normalizedPhysicalTrial, normalizedWeightedOutput hε) ∈
      (originalWeightedPhysicalChargeColumn pairedAlgebraData pairedGaugeData hε).graph := by
  rw [originalWeightedPhysicalChargeColumn_graph_eq]
  apply (originalWeightedPhysicalChargeGraph_mem_iff pairedAlgebraData pairedGaugeData hε _).mpr
  rw [normalizedWeightedOutput_reciprocal]
  exact (originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData).mem_graph normalizedNativeInput

theorem normalized_weighted_domain {ε : ℝ} (hε : 0 < ε) :
    normalizedPhysicalTrial ∈
      (originalWeightedPhysicalChargeColumn pairedAlgebraData pairedGaugeData hε).domain :=
  LinearPMap.mem_domain_of_mem_graph (normalized_weighted_graph hε)

#print axioms literalSection_envelope
#print axioms originalGaussianTrial_envelope
#print axioms originalGaussianTrial_fderiv_envelope
#print axioms kineticField_envelope
#print axioms potentialField_envelope
#print axioms originalGaussianTrial_charge_envelope
#print axioms originalRadialWeight_envelope
#print axioms weightedChargeField_memLp
#print axioms weightedChargeL2_reciprocal
#print axioms normalizedWeightedOutput_reciprocal
#print axioms normalized_weighted_graph
#print axioms normalized_weighted_domain

end
end FCP.BFSSFixed52WeightedTrial
