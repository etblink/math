import diagnostics.Fixed52ExchangeChunks.ChargeOutput

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52WeakPairing
noncomputable section

open OAI OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSFixed52 FCP.BFSSFixed52PolynomialDerivative
open FCP.BFSSFixed52TrialIntegrability FCP.BFSSFixed52ChargeOutput
open FCP.BFSSMOLL2G0 FCP.BFSSMOLL2H0 FCP.BFSSMOLL2J0 FCP.BFSSMOLL2L0
open FCP.BFSSLOC5 FCP.BFSSICDB0 FCP.BFSSICDC0
open FCP.BFSSSU2PhysicalDomainL6H5E8AY
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSFixed52Independent FCP.BFSSFixed52DomainAdapter
open MeasureTheory Filter
open scoped BigOperators ComplexConjugate

open private innerRealBilin from OAI.MathematicalPhysics.BFSS.Core

private def direction {N : ℕ} (i : SpaceIndex) (A : ColorIndex N) : Boson N :=
  EuclideanSpace.single (i, A) 1

private def kineticTerm {N : ℕ} (M : AlgebraData N) (a : SpinIndex)
    (i : SpaceIndex) (A : ColorIndex N) (b : SpinIndex)
    (u : Boson N → Fermion N) (x : Boson N) : Fermion N :=
  (-Complex.I * (M.gamma i a b : ℂ)) •
    M.theta b A (fderiv ℝ u x (direction i A))

private theorem core_memLp {N : ℕ} (f : SmoothCore N) :
    MemLp (f : Boson N → Fermion N) 2 volume :=
  f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport

private theorem core_direction_memLp {N : ℕ} (f : SmoothCore N)
    (i : SpaceIndex) (A : ColorIndex N) :
    MemLp (fun x => fderiv ℝ (f : Boson N → Fermion N) x (direction i A)) 2 volume := by
  have he : (fun x => fderiv ℝ (f : Boson N → Fermion N) x (direction i A)) =
      (coordinateDerivative i A f : Boson N → Fermion N) := by
    funext x
    exact (coordinateDerivative_apply i A f x).symm
  rw [he]
  exact core_memLp (coordinateDerivative i A f)

private theorem kineticTerm_memLp {N : ℕ} (M : AlgebraData N) (a : SpinIndex)
    (i : SpaceIndex) (A : ColorIndex N) (b : SpinIndex)
    (u : Boson N → Fermion N)
    (h : MemLp (fun x => fderiv ℝ u x (direction i A)) 2 volume) :
    MemLp (kineticTerm M a i A b u) 2 volume :=
  (h.continuousLinearMap_comp (M.theta b A)).const_smul
    (-Complex.I * (M.gamma i a b : ℂ))

/-- Pair a single literal kinetic summand with a smooth compactly supported test. -/
theorem kineticTerm_pairing {N : ℕ} (M : AlgebraData N) (a : SpinIndex)
    (i : SpaceIndex) (A : ColorIndex N) (b : SpinIndex)
    (f : SmoothCore N) (u : Boson N → Fermion N)
    (hu : Differentiable ℝ u) (h2 : MemLp u 2 volume)
    (hD : MemLp (fderiv ℝ u) 2 volume) :
    (∫ x, inner ℂ (kineticTerm M a i A b f x) (u x)) =
      ∫ x, inner ℂ (f x) (kineticTerm M a i A b u x) := by
  let e := direction i A
  let T := M.theta b A
  let L := T.restrictScalars ℝ
  let w : Boson N → Fermion N := L ∘ u
  have hw : Differentiable ℝ w := L.differentiable.comp hu
  have hwD (x : Boson N) : fderiv ℝ w x e = T (fderiv ℝ u x e) := by
    have h := (L.hasFDerivAt.comp x (hu x).hasFDerivAt).fderiv
    change fderiv ℝ w x = L.comp (fderiv ℝ u x) at h
    rw [h]
    rfl
  have h2w : MemLp w 2 volume := h2.continuousLinearMap_comp T
  have h2Dw : MemLp (fun x => fderiv ℝ w x e) 2 volume := by
    have he : (fun x => fderiv ℝ w x e) =
        (fun x => T (fderiv ℝ u x e)) := funext hwD
    rw [he]
    exact (derivative_direction_memLp volume u hD e).continuousLinearMap_comp T
  have h1 := original_memLp_inner_integrable
    (fun x => fderiv ℝ (f : Boson N → Fermion N) x e) w
    (core_direction_memLp f i A) h2w
  have h2' := original_memLp_inner_integrable (f : Boson N → Fermion N)
    (fun x => fderiv ℝ w x e) (core_memLp f) h2Dw
  have h3 := original_memLp_inner_integrable (f : Boson N → Fermion N) w (core_memLp f) h2w
  have hibp : (∫ x, inner ℂ (f x) (fderiv ℝ w x e)) =
      -∫ x, inner ℂ (fderiv ℝ (f : Boson N → Fermion N) x e) (w x) :=
    integral_bilinear_fderiv_right_eq_neg_left_of_integrable
      (B := innerRealBilin) h1 h2' h3
      (fun x _ => (f.contDiff.differentiable (by simp)).differentiableAt)
      (fun x _ => hw x)
  let c : ℂ := -Complex.I * (M.gamma i a b : ℂ)
  have hc : conj c = -c := by
    simp only [c, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg, neg_mul]
  have hsym (v z : Fermion N) : inner ℂ (T v) z = inner ℂ v (T z) :=
    (M.theta_selfAdjoint b A).isSymmetric v z
  change (∫ x, inner ℂ (c • T (fderiv ℝ (f : Boson N → Fermion N) x e)) (u x)) =
      ∫ x, inner ℂ (f x) (c • T (fderiv ℝ u x e))
  simp only [inner_smul_left, inner_smul_right, hsym]
  change (∫ x, conj c * inner ℂ (fderiv ℝ (f : Boson N → Fermion N) x e) (w x)) =
      ∫ x, c * inner ℂ (f x) (T (fderiv ℝ u x e))
  simp only [← hwD, integral_const_mul, hc, hibp, mul_neg, neg_mul]
  rw [integral_neg, integral_const_mul]

/-- Preserve both L2 membership and the pairing under a finite sum. -/
private theorem finite_pairing {N : ℕ} {I : Type*} (s : Finset I)
    (f u : Boson N → Fermion N) (hf : MemLp f 2 volume) (hu : MemLp u 2 volume)
    (P R : I → Boson N → Fermion N)
    (h : ∀ j ∈ s, MemLp (P j) 2 volume ∧ MemLp (R j) 2 volume ∧
      (∫ x, inner ℂ (P j x) (u x)) = ∫ x, inner ℂ (f x) (R j x)) :
    MemLp (fun x => ∑ j ∈ s, P j x) 2 volume ∧
    MemLp (fun x => ∑ j ∈ s, R j x) 2 volume ∧
    (∫ x, inner ℂ (∑ j ∈ s, P j x) (u x)) =
      ∫ x, inner ℂ (f x) (∑ j ∈ s, R j x) := by
  refine ⟨memLp_finsetSum s (fun j hj => (h j hj).1),
    memLp_finsetSum s (fun j hj => (h j hj).2.1), ?_⟩
  simp only [sum_inner, inner_sum]
  rw [integral_finsetSum s (fun j hj => original_memLp_inner_integrable
      (P j) u (h j hj).1 hu),
    integral_finsetSum s (fun j hj => original_memLp_inner_integrable
      f (R j) hf (h j hj).2.1)]
  exact Finset.sum_congr rfl (fun j hj => (h j hj).2.2)

theorem kineticField_pairing {N : ℕ} (M : AlgebraData N) (a : SpinIndex)
    (f : SmoothCore N) (u : Boson N → Fermion N)
    (hu : Differentiable ℝ u) (h2 : MemLp u 2 volume)
    (hD : MemLp (fderiv ℝ u) 2 volume) :
    (∫ x, inner ℂ (kineticField M a f x) (u x)) =
      ∫ x, inner ℂ (f x) (kineticField M a u x) := by
  let P (i : SpaceIndex) (A : ColorIndex N) (b : SpinIndex) := kineticTerm M a i A b f
  let R (i : SpaceIndex) (A : ColorIndex N) (b : SpinIndex) := kineticTerm M a i A b u
  have hterm (i : SpaceIndex) (A : ColorIndex N) (b : SpinIndex) :
      MemLp (P i A b) 2 volume ∧ MemLp (R i A b) 2 volume ∧
      (∫ x, inner ℂ (P i A b x) (u x)) = ∫ x, inner ℂ (f x) (R i A b x) :=
    ⟨kineticTerm_memLp M a i A b f (core_direction_memLp f i A),
      kineticTerm_memLp M a i A b u (derivative_direction_memLp volume u hD (direction i A)),
      kineticTerm_pairing M a i A b f u hu h2 hD⟩
  have hB (i : SpaceIndex) (A : ColorIndex N) :=
    finite_pairing Finset.univ (f : Boson N → Fermion N) u (core_memLp f) h2
      (P i A) (R i A) (fun b _ => hterm i A b)
  have hA (i : SpaceIndex) :=
    finite_pairing Finset.univ (f : Boson N → Fermion N) u (core_memLp f) h2
      (fun A x => ∑ b : SpinIndex, P i A b x)
      (fun A x => ∑ b : SpinIndex, R i A b x) (fun A _ => hB i A)
  have hI := finite_pairing Finset.univ (f : Boson N → Fermion N) u (core_memLp f) h2
    (fun i x => ∑ A : ColorIndex N, ∑ b : SpinIndex, P i A b x)
    (fun i x => ∑ A : ColorIndex N, ∑ b : SpinIndex, R i A b x) (fun i _ => hA i)
  exact hI.2.2

theorem ordinaryChargeField_weak_pair {N : ℕ} (M : AlgebraData N) (a : SpinIndex)
    (u : Boson N → Fermion N) (hu : Differentiable ℝ u)
    (hsm : StronglyMeasurable u) (h2 : MemLp u 2 volume)
    (hD : MemLp (fderiv ℝ u) 2 volume)
    (hw : MemLp (fun x : Boson N => ‖x‖ ^ 2 • u x) 2 volume) :
    ChargeWeakPair M a u (ordinaryChargeField M a u) := by
  intro f
  have hk := original_memLp_inner_integrable (kineticCore M a f) u
    (core_memLp (kineticCore M a f)) h2
  have hp := original_memLp_inner_integrable (f : Boson N → Fermion N)
    (potentialField M a u) (core_memLp f) (potentialField_weighted_memLp M a u hsm hw)
  have hkr := original_memLp_inner_integrable (f : Boson N → Fermion N)
    (kineticField M a u) (core_memLp f) (kineticField_memLp M a u hD)
  have hkin := kineticField_pairing M a f u hu h2 hD
  simp only [kineticField_core_apply] at hkin
  simp only [charge_apply_split, inner_add_left, potentialField_pairing,
    ordinaryChargeField, Pi.add_apply, inner_add_right]
  rw [integral_add hk hp, integral_add hkr hp, hkin]

theorem originalGaussianTrial_weak_pair (M : AlgebraData 2) (a : SpinIndex) (v : Fermion 2) :
    ChargeWeakPair M a (originalGaussianTrial M v)
      (ordinaryChargeField M a (originalGaussianTrial M v)) :=
  ordinaryChargeField_weak_pair M a (originalGaussianTrial M v)
    ((originalGaussianTrial_contDiff_one M v).differentiable (by norm_num))
    (originalGaussianTrial_contDiff_one M v).continuous.stronglyMeasurable
    (originalGaussianTrial_memLp M v) (originalGaussianTrial_fderiv_memLp M v)
    (originalGaussianTrial_quadratic_memLp M v)

attribute [local irreducible] pairedAlgebraData originalFixed52HilbertTrial normalizedFixed52HilbertTrial

def fixed52ChargeL2 (a : SpinIndex) : FullL2 2 :=
  originalGaussianTrialChargeL2 pairedAlgebraData a originalFixed52Seed

theorem original_fixed52_hilbert_weak_pair (a : SpinIndex) (f : SmoothCore 2) :
    inner ℂ (coreToL2 (pairedAlgebraData.charge a f)) originalFixed52HilbertTrial =
      inner ℂ (coreToL2 f) (fixed52ChargeL2 a) := by
  rw [core_hilbert_pairing, core_hilbert_pairing]
  have hl : (∫ x, inner ℂ (pairedAlgebraData.charge a f x) (originalFixed52HilbertTrial x)) =
      ∫ x, inner ℂ (pairedAlgebraData.charge a f x)
        (originalGaussianTrial pairedAlgebraData originalFixed52Seed x) := by
    apply integral_congr_ae
    filter_upwards [original_fixed52_hilbert_representative] with x hx
    rw [hx]
  have hr : (∫ x, inner ℂ (f x) (fixed52ChargeL2 a x)) =
      ∫ x, inner ℂ (f x)
        (ordinaryChargeField pairedAlgebraData a
          (originalGaussianTrial pairedAlgebraData originalFixed52Seed) x) := by
    apply integral_congr_ae
    filter_upwards [originalGaussianTrialChargeL2_ae pairedAlgebraData a originalFixed52Seed] with x hx
    change inner ℂ (f x) (originalGaussianTrialChargeL2 pairedAlgebraData a originalFixed52Seed x) = _
    rw [hx]
  rw [hl, hr]
  exact originalGaussianTrial_weak_pair pairedAlgebraData a originalFixed52Seed f

def normalizedFixed52ChargeL2 (a : SpinIndex) : FullL2 2 :=
  ‖originalFixed52HilbertTrial‖⁻¹ • fixed52ChargeL2 a

/-- Transfer a pairing through a common real scalar on the abstract Hilbert carrier. -/
private theorem scale_hilbert_pair {N : ℕ} (p q u v : FullL2 N) (c : ℝ)
    (h : inner ℂ p u = inner ℂ q v) :
    inner ℂ p (c • u) = inner ℂ q (c • v) := by
  calc
    inner ℂ p (c • u) = c • inner ℂ p u := inner_smul_right_eq_smul p u c
    _ = c • inner ℂ q v := congrArg (fun z : ℂ => c • z) h
    _ = inner ℂ q (c • v) := (inner_smul_right_eq_smul q v c).symm

theorem normalized_fixed52_hilbert_weak_pair (a : SpinIndex) (f : SmoothCore 2) :
    inner ℂ (coreToL2 (pairedAlgebraData.charge a f)) normalizedFixed52HilbertTrial =
      inner ℂ (coreToL2 f) (normalizedFixed52ChargeL2 a) := by
  unfold normalizedFixed52HilbertTrial normalizedFixed52ChargeL2
  exact scale_hilbert_pair (N := 2)
    (coreToL2 (pairedAlgebraData.charge a f)) (coreToL2 f)
    originalFixed52HilbertTrial (fixed52ChargeL2 a)
    ‖originalFixed52HilbertTrial‖⁻¹ (original_fixed52_hilbert_weak_pair a f)

theorem original_fixed52_native_domain :
    originalPhysicalTrial ∈
      (originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData).domain :=
  original_trial_native_domain_of_weak_pair 0 (fixed52ChargeL2 0)
    (original_fixed52_hilbert_weak_pair 0)

theorem normalized_fixed52_native_domain :
    normalizedPhysicalTrial ∈
      (originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData).domain :=
  normalized_trial_native_domain_of_weak_pair 0 (normalizedFixed52ChargeL2 0)
    (normalized_fixed52_hilbert_weak_pair 0)

theorem normalized_fixed52_native_unit :
    normalizedPhysicalTrial ∈
      (originalMinimalPhysicalHilbertChargeColumn pairedAlgebraData pairedGaugeData).domain ∧
      ‖(normalizedPhysicalTrial : FullL2 2)‖ = 1 :=
  ⟨normalized_fixed52_native_domain, normalized_fixed52_hilbert_trial_norm⟩

#print axioms kineticTerm_pairing
#print axioms kineticField_pairing
#print axioms ordinaryChargeField_weak_pair
#print axioms originalGaussianTrial_weak_pair
#print axioms original_fixed52_hilbert_weak_pair
#print axioms normalized_fixed52_hilbert_weak_pair
#print axioms original_fixed52_native_domain
#print axioms normalized_fixed52_native_domain
#print axioms normalized_fixed52_native_unit

end
end FCP.BFSSFixed52WeakPairing
