import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD60R3RegulatedEigenTwoPointwise

/-! Integrate the qualified pointwise equality and identify the weighted mass. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD60IntegralR3
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyX0OriginalXiNormAndCutoff
open FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD37 FCP.BFSSP3AuxHardyG18HBD38
open FCP.BFSSP3AuxHardyG18HBD40 FCP.BFSSP3AuxHardyG18HBD41 FCP.BFSSP3AuxHardyG18HBD60R3
open scoped BigOperators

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

private theorem integrate_diagonal_of_pointwise {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (t c : X → ℂ) (m : X → ℝ) (A : ℝ)
    (hpoint : ∀ x, t x = ((2 * m x : ℝ) : ℂ) + c x)
    (hm : Integrable m μ) (hc : Integrable c μ) (hA : (∫ x, m x ∂μ) = A) :
    (∫ x, t x ∂μ).re = 2 * A + (∫ x, c x ∂μ).re := by
  let mass : X → ℝ := fun x => 2 * m x
  let massC : X → ℂ := fun x => (mass x : ℂ)
  have hmassC : Integrable massC μ := (hm.const_mul (2 : ℝ)).ofReal
  have hsplit : (∫ x, massC x + c x ∂μ) =
      (∫ x, massC x ∂μ) + ∫ x, c x ∂μ :=
    integral_add hmassC hc
  have hint : (∫ x, t x ∂μ) = ∫ x, massC x + c x ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall hpoint)
  have hcast : (∫ x, massC x ∂μ) = Complex.ofReal (∫ x, mass x ∂μ) :=
    integral_complex_ofReal (μ := μ) (f := mass)
  have hreal : (∫ x, massC x ∂μ).re = 2 * A := by
    calc
      _ = (Complex.ofReal (∫ x, mass x ∂μ)).re := congrArg Complex.re hcast
      _ = (∫ x, mass x ∂μ) := Complex.ofReal_re _
      _ = 2 * (∫ x, m x ∂μ) := integral_const_mul (2 : ℝ) m
      _ = _ := congrArg (fun b : ℝ => 2 * b) hA
  calc
    _ = ((∫ x, massC x ∂μ) + ∫ x, c x ∂μ).re := congrArg Complex.re (hint.trans hsplit)
    _ = (∫ x, massC x ∂μ).re + (∫ x, c x ∂μ).re := Complex.add_re _ _
    _ = _ := congrArg (fun b : ℝ => b + (∫ x, c x ∂μ).re) hreal

#check integrate_diagonal_of_pointwise

private theorem regulatedMass_integrable {ε : ℝ} (hε : 0 < ε) (f : SmoothCore 2) :
    Integrable (fun x : Boson 2 => regulatedHardyWeight ε x * ‖f x‖ ^ 2) :=
  weighted_core_square_integrable (regulatedHardyWeight ε)
    (regulatedHardyWeight_contDiff hε).continuous f

#check regulatedMass_integrable

/-- Integrate the literal diagonal equality under the pointwise generator hypothesis. -/
theorem originalRegulatedEigenTwo_diagonal_re (M : AlgebraData 2) {ε : ℝ}
    (hε : 0 < ε) (f : SmoothCore 2)
    (hJ : ∀ x : Boson 2, originalFourPlaneGeneratorValue M f x = (2 : ℂ) • f x) :
    (∫ x : Boson 2, inner ℂ (f x) (originalRegulatedAnticommutatorValue M ε f x)).re =
      2 * ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 +
        (∫ x : Boson 2, inner ℂ (f x) (originalRegulatedCutoffCorrectionValue M ε f x)).re := by
  let t : Boson 2 → ℂ := fun x => inner ℂ (f x) (originalRegulatedAnticommutatorValue M ε f x)
  let c : Boson 2 → ℂ := fun x => inner ℂ (f x) (originalRegulatedCutoffCorrectionValue M ε f x)
  let m : Boson 2 → ℝ := fun x => regulatedHardyWeight ε x * ‖f x‖ ^ 2
  let A : ℝ := ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2
  have hpoint (x : Boson 2) : t x = ((2 * m x : ℝ) : ℂ) + c x :=
    originalRegulatedEigenTwo_pointwise M ε f x (hJ x)
  have hm : Integrable m := regulatedMass_integrable hε f
  have hc : Integrable c := cutoff_inner_integrable M hε f
  have hA : (∫ x : Boson 2, m x) = A :=
    (originalRegulatedReciprocal_core_norm_sq hε f).symm
  exact integrate_diagonal_of_pointwise (volume : Measure (Boson 2)) t c m A hpoint hm hc hA

#print axioms originalRegulatedEigenTwo_diagonal_re
end
end FCP.BFSSP3AuxHardyG18HBD60IntegralR3
