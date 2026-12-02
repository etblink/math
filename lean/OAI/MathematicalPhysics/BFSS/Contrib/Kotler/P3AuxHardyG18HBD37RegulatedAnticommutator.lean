import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD36RegulatedCoreCoefficients
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The original reciprocal-square cutoff and the pointwise four-plane anticommutator. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD37
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSP3AuxR0AOriginalRadialScalar
open FCP.BFSSP3AuxHardyG5OriginalPotentialTauCAR
open FCP.BFSSP3AuxHardyG7OriginalTauSmoothCore
open FCP.BFSSP3AuxHardyG14OriginalCoreAnticommutatorCollapse
open FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic
open FCP.BFSSP3AuxHardyX0OriginalXiNormAndCutoff FCP.BFSSP3AuxHardyG18HBD36
open scoped BigOperators

private theorem regulatedHardyWeight_eq_inv (ε : ℝ) :
    regulatedHardyWeight ε = fun x => (‖x‖ ^ 2 + ε ^ 2)⁻¹ := by
  funext x
  rw [regulatedHardyWeight, originalRadialWeight_sq]

private theorem regulatedDenominator_ne_zero {ε : ℝ} (hε : 0 < ε) (x : Boson 2) :
    ‖x‖ ^ 2 + ε ^ 2 ≠ 0 :=
  ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hε 2))

theorem regulatedHardyWeight_contDiff {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (regulatedHardyWeight ε) := by
  rw [regulatedHardyWeight_eq_inv]
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : Boson 2 => ‖x‖ ^ 2 + ε ^ 2) :=
    (contDiff_norm_sq ℝ).add contDiff_const
  exact h.inv (regulatedDenominator_ne_zero hε)

/-- Differentiate the reciprocal square on the original bosonic carrier. -/
theorem regulatedHardyWeight_cutoffGradient {ε : ℝ} (hε : 0 < ε) (x : Boson 2) :
    cutoffGradient (regulatedHardyWeight ε) x =
      (-2 * regulatedHardyWeight ε x ^ 2) • x := by
  have hbase : HasFDerivAt (fun y : Boson 2 => ‖y‖ ^ 2 + ε ^ 2)
      (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const _
  have hderiv : fderiv ℝ (fun y : Boson 2 => (‖y‖ ^ 2 + ε ^ 2)⁻¹) x =
      (-((‖x‖ ^ 2 + ε ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ x) :=
    ((hasDerivAt_inv (regulatedDenominator_ne_zero hε x)).comp_hasFDerivAt x hbase).fderiv
  apply PiLp.ext
  intro p
  have hinner : inner ℝ x (EuclideanSpace.single p (1 : ℝ)) = x p := by
    simpa using (EuclideanSpace.inner_single_right p (1 : ℝ) x)
  change fderiv ℝ (regulatedHardyWeight ε) x (EuclideanSpace.single p 1) =
    (-2 * regulatedHardyWeight ε x ^ 2) * x p
  rw [regulatedHardyWeight_eq_inv, hderiv, two_smul]
  change -((‖x‖ ^ 2 + ε ^ 2) ^ 2)⁻¹ *
      (inner ℝ x (EuclideanSpace.single p 1) + inner ℝ x (EuclideanSpace.single p 1)) =
    (-2 * ((‖x‖ ^ 2 + ε ^ 2)⁻¹) ^ 2) * x p
  rw [hinner]
  simp only [inv_pow]
  ring

/-- The exact product rule has a positive imaginary cutoff correction. -/
theorem originalRegulatedCharge_cutoff_apply (M : AlgebraData 2) {ε : ℝ} (hε : 0 < ε)
    (a : SpinIndex) (f : SmoothCore 2) (x : Boson 2) :
    M.charge a (realCutoff (regulatedHardyWeight ε) (regulatedHardyWeight_contDiff hε) f) x =
      (regulatedHardyWeight ε x : ℂ) • M.charge a f x +
        ((2 : ℂ) * Complex.I * (regulatedHardyWeight ε x : ℂ) ^ 2) •
          originalHardyXi M a x (f x) := by
  let r : ℝ := -2 * regulatedHardyWeight ε x ^ 2
  have hsym : originalHardyXi M a (r • x) = r • originalHardyXi M a x :=
    map_smul (M.principalSymbolLinear a) r x
  have hc : (-Complex.I) * (r : ℂ) =
      (2 : ℂ) * Complex.I * (regulatedHardyWeight ε x : ℂ) ^ 2 := by
    unfold r
    push_cast
    ring
  rw [originalHardyXi_charge_realCutoff, regulatedHardyWeight_cutoffGradient hε x]
  change (regulatedHardyWeight ε x : ℂ) • M.charge a f x +
      (-Complex.I) • originalHardyXi M a (r • x) (f x) = _
  rw [hsym]
  simp only [smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  exact congrArg (fun c : ℂ => (regulatedHardyWeight ε x : ℂ) • M.charge a f x +
    c • originalHardyXi M a x (f x)) hc

private def originalPlaneTauCore (M : AlgebraData 2) (a : SpinIndex) (t : Fin 4) :
    SmoothCore 2 →ₗ[ℂ] SmoothCore 2 :=
  originalHardyTauCore M (planeLeft t) (planeRight t) a

/-- The sum of the original four individual tau maps on the full smooth core. -/
def originalFourPlaneTauCore (M : AlgebraData 2) (a : SpinIndex) :
    SmoothCore 2 →ₗ[ℂ] SmoothCore 2 :=
  ∑ t : Fin 4, originalPlaneTauCore M a t

theorem originalFourPlaneTauCore_apply (M : AlgebraData 2) (a : SpinIndex)
    (f : SmoothCore 2) (x : Boson 2) :
    originalFourPlaneTauCore M a f x =
      (∑ t : Fin 4, originalHardyTau M (planeLeft t) (planeRight t) a x) (f x) := by
  simp only [originalFourPlaneTauCore, LinearMap.sum_apply, _root_.sum_apply, originalPlaneTauCore,
    originalHardyTauCore_apply]

private def originalPlaneGeneratorValue (M : AlgebraData 2) (f : SmoothCore 2)
    (x : Boson 2) (t : Fin 4) : Fermion 2 :=
  (-Complex.I) •
    ((∑ B : ColorIndex 2,
      ((x (planeLeft t, B) : ℂ) • coordinateDerivative (planeRight t) B f x -
        (x (planeRight t, B) : ℂ) • coordinateDerivative (planeLeft t) B f x)) +
      ∑ B : ColorIndex 2, ∑ b : SpinIndex, ∑ d : SpinIndex,
        ((1 / 4 : ℂ) * ((M.gamma (planeLeft t) * M.gamma (planeRight t)) b d : ℂ)) •
          M.theta b B (M.theta d B (f x)))

/-- The pointwise orbital and Fock generator from the original four-plane identity. -/
def originalFourPlaneGeneratorValue (M : AlgebraData 2) (f : SmoothCore 2) (x : Boson 2) :
    Fermion 2 :=
  ∑ t : Fin 4, originalPlaneGeneratorValue M f x t

/-- Distribute the four-plane sum before inserting the source operators. -/
private theorem charge_tau_sum_apply (Q : SmoothCore 2 →ₗ[ℂ] SmoothCore 2)
    (T : Fin 4 → SmoothCore 2 →ₗ[ℂ] SmoothCore 2) (f : SmoothCore 2) (x : Boson 2) :
    Q ((∑ t : Fin 4, T t) f) x + (∑ t : Fin 4, T t) (Q f) x =
      ∑ t : Fin 4, (Q (T t f) x + T t (Q f) x) := by
  simp only [LinearMap.sum_apply, map_sum, _root_.sum_apply, Finset.sum_add_distrib]

private theorem sum_plane_charge_apply
    (Q Tau : SpinIndex → SmoothCore 2 →ₗ[ℂ] SmoothCore 2)
    (T : SpinIndex → Fin 4 → SmoothCore 2 →ₗ[ℂ] SmoothCore 2)
    (f : SmoothCore 2) (x : Boson 2) (G : Fin 4 → Fermion 2) (generator : Fermion 2)
    (hTau : ∀ a, Tau a = ∑ t : Fin 4, T a t)
    (hplane : ∀ t : Fin 4, (∑ a : SpinIndex,
      (Q a (T a t f) x + T a t (Q a f) x)) = G t)
    (hGenerator : (∑ t : Fin 4, G t) = generator) :
    (∑ a : SpinIndex, (Q a (Tau a f) x + Tau a (Q a f) x)) = generator := by
  calc
    _ = ∑ a : SpinIndex, ∑ t : Fin 4, (Q a (T a t f) x + T a t (Q a f) x) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hTau a]
      exact charge_tau_sum_apply (Q a) (T a) f x
    _ = ∑ t : Fin 4, ∑ a : SpinIndex, (Q a (T a t f) x + T a t (Q a f) x) :=
      Finset.sum_comm
    _ = ∑ t : Fin 4, G t := Finset.sum_congr rfl (fun t _ => hplane t)
    _ = _ := hGenerator

private theorem originalPlaneChargeTauCore_sum_apply (M : AlgebraData 2)
    (f : SmoothCore 2) (x : Boson 2) (t : Fin 4) :
    (∑ a : SpinIndex, (M.charge a (originalPlaneTauCore M a t f) x +
      originalPlaneTauCore M a t (M.charge a f) x)) = originalPlaneGeneratorValue M f x t := by
  have hne : planeLeft t ≠ planeRight t := by
    intro h
    have h' : 2 * t.val = 2 * t.val + 1 := congrArg Fin.val h
    omega
  unfold originalPlaneTauCore originalPlaneGeneratorValue
  exact originalChargeTauCore_sum_apply M (planeLeft t) (planeRight t) hne f x

set_option maxHeartbeats 800000 in
theorem originalFourPlaneTauCore_anticommutator (M : AlgebraData 2)
    (f : SmoothCore 2) (x : Boson 2) :
    (∑ a : SpinIndex,
      (M.charge a (originalFourPlaneTauCore M a f) x +
        originalFourPlaneTauCore M a (M.charge a f) x)) =
      originalFourPlaneGeneratorValue M f x := by
  have h := sum_plane_charge_apply M.charge (originalFourPlaneTauCore M)
    (originalPlaneTauCore M) f x (originalPlaneGeneratorValue M f x)
    (originalFourPlaneGeneratorValue M f x) (fun _ => rfl)
    (originalPlaneChargeTauCore_sum_apply M f x) rfl
  exact h

/-- The four-plane pointwise identity with the original reciprocal-square cutoff. -/
theorem originalRegulatedFourPlaneAnticommutator (M : AlgebraData 2) {ε : ℝ} (hε : 0 < ε)
    (f : SmoothCore 2) (x : Boson 2) :
    (∑ a : SpinIndex,
      (M.charge a (realCutoff (regulatedHardyWeight ε) (regulatedHardyWeight_contDiff hε)
          (originalFourPlaneTauCore M a f)) x +
        (regulatedHardyWeight ε x : ℂ) • originalFourPlaneTauCore M a (M.charge a f) x)) =
      (regulatedHardyWeight ε x : ℂ) • originalFourPlaneGeneratorValue M f x +
        ((2 : ℂ) * Complex.I * (regulatedHardyWeight ε x : ℂ) ^ 2) •
          (∑ a : SpinIndex, originalHardyXi M a x (originalFourPlaneTauCore M a f x)) := by
  rw [← originalFourPlaneTauCore_anticommutator M f x]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [originalRegulatedCharge_cutoff_apply M hε a (originalFourPlaneTauCore M a f) x, smul_add]
  exact add_right_comm _ _ _

#print axioms regulatedHardyWeight_contDiff
#print axioms regulatedHardyWeight_cutoffGradient
#print axioms originalRegulatedCharge_cutoff_apply
#print axioms originalFourPlaneTauCore_apply
#print axioms originalFourPlaneTauCore_anticommutator
#print axioms originalRegulatedFourPlaneAnticommutator
end
end FCP.BFSSP3AuxHardyG18HBD37
