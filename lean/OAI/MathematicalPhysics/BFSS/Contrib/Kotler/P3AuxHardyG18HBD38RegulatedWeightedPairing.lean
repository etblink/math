import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD37RegulatedAnticommutator

/-! Pair the regulated four-plane anticommutator on the original full smooth core. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD38
noncomputable section
open MeasureTheory
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSP3AuxHardyG5OriginalPotentialTauCAR
open FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic
open FCP.BFSSP3AuxHardyG15OriginalTauCoefficientNormReduction
open FCP.BFSSP3AuxHardyX0OriginalXiNormAndCutoff
open FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD37
open scoped BigOperators

/-- The four-plane tau multiplier followed by the original positive regulator. -/
def originalRegulatedWeightedTau (M : AlgebraData 2) {ε : ℝ} (hε : 0 < ε)
    (a : SpinIndex) : SmoothCore 2 →ₗ[ℂ] SmoothCore 2 :=
  (realCutoff (regulatedHardyWeight ε) (regulatedHardyWeight_contDiff hε)).comp
    (originalFourPlaneTauCore M a)

private theorem originalRegulatedWeightedTau_core (M : AlgebraData 2) {ε : ℝ}
    (hε : 0 < ε) (a : SpinIndex) (f : SmoothCore 2) :
    originalRegulatedWeightedTau M hε a f =
      realCutoff (regulatedHardyWeight ε) (regulatedHardyWeight_contDiff hε)
        (originalFourPlaneTauCore M a f) :=
  LinearMap.comp_apply
    (realCutoff (regulatedHardyWeight ε) (regulatedHardyWeight_contDiff hε))
    (originalFourPlaneTauCore M a) f

private theorem originalRegulatedWeightedTau_apply (M : AlgebraData 2) {ε : ℝ}
    (hε : 0 < ε) (a : SpinIndex) (f : SmoothCore 2) (x : Boson 2) :
    originalRegulatedWeightedTau M hε a f x =
      (regulatedHardyWeight ε x : ℂ) • originalFourPlaneTauCore M a f x := rfl

private theorem originalFourPlaneTau_fiber_symmetric (M : AlgebraData 2)
    (a : SpinIndex) (x : Boson 2) (v w : Fermion 2) :
    inner ℂ ((∑ t : Fin 4, originalHardyTau M (planeLeft t) (planeRight t) a x) v) w =
      inner ℂ v ((∑ t : Fin 4, originalHardyTau M (planeLeft t) (planeRight t) a x) w) := by
  rw [originalHardyTau_fourPlane_sum_eq_cliffordLinear M planeLeft planeRight a x]
  exact (M.cliffordLinear_selfAdjoint _).isSymmetric v w

theorem originalRegulatedWeightedTau_symmetric (M : AlgebraData 2) {ε : ℝ}
    (hε : 0 < ε) (a : SpinIndex) :
    CoreSymmetric (originalRegulatedWeightedTau M hε a) := by
  intro f g
  rw [coreToL2_inner, coreToL2_inner]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [originalRegulatedWeightedTau_apply M hε a f x,
    originalRegulatedWeightedTau_apply M hε a g x,
    originalFourPlaneTauCore_apply M a f x, originalFourPlaneTauCore_apply M a g x]
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  exact congrArg (fun z : ℂ => (regulatedHardyWeight ε x : ℂ) * z)
    (originalFourPlaneTau_fiber_symmetric M a x (f x) (g x))

#print axioms originalRegulatedWeightedTau_symmetric

/-- The pointwise regulated generator and its cutoff correction, from G18HBD37. -/
def originalRegulatedAnticommutatorValue (M : AlgebraData 2) (ε : ℝ)
    (f : SmoothCore 2) (x : Boson 2) : Fermion 2 :=
  (regulatedHardyWeight ε x : ℂ) • originalFourPlaneGeneratorValue M f x +
    ((2 : ℂ) * Complex.I * (regulatedHardyWeight ε x : ℂ) ^ 2) •
      (∑ a : SpinIndex, originalHardyXi M a x (originalFourPlaneTauCore M a f x))

#check originalRegulatedAnticommutatorValue

private theorem corePair_sum_integral (f : SmoothCore 2) (p q : SpinIndex → SmoothCore 2) :
    (∑ a : SpinIndex, (inner ℂ (coreToL2 f) (coreToL2 (p a)) +
      inner ℂ (coreToL2 f) (coreToL2 (q a)))) =
      ∫ x : Boson 2, inner ℂ (f x) (∑ a : SpinIndex, (p a x + q a x)) := by
  let pq : SpinIndex → SmoothCore 2 := fun a => p a + q a
  have hpair : (∑ a : SpinIndex, (inner ℂ (coreToL2 f) (coreToL2 (p a)) +
      inner ℂ (coreToL2 f) (coreToL2 (q a)))) =
      inner ℂ (coreToL2 f) (coreToL2 (∑ a : SpinIndex, pq a)) := by
    rw [map_sum, inner_sum]
    apply Finset.sum_congr rfl
    intro a _
    change _ = inner ℂ (coreToL2 f) (coreToL2 (p a + q a))
    rw [map_add, inner_add_right]
  rw [hpair, coreToL2_inner]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [pq, _root_.sum_apply, IsAddApply.add_apply]

#check corePair_sum_integral

private theorem symmetricCore_sum_pairing
    (Q B : SpinIndex → SmoothCore 2 →ₗ[ℂ] SmoothCore 2)
    (hQ : ∀ a, CoreSymmetric (Q a)) (hB : ∀ a, CoreSymmetric (B a))
    (f g : SmoothCore 2) (value : Boson 2 → Fermion 2)
    (hvalue : ∀ x, (∑ a : SpinIndex, (Q a (B a g) x + B a (Q a g) x)) = value x) :
    (∑ a : SpinIndex, (inner ℂ (coreToL2 (Q a f)) (coreToL2 (B a g)) +
      inner ℂ (coreToL2 (B a f)) (coreToL2 (Q a g)))) =
      ∫ x : Boson 2, inner ℂ (f x) (value x) := by
  calc
    _ = ∑ a : SpinIndex, (inner ℂ (coreToL2 f) (coreToL2 (Q a (B a g))) +
        inner ℂ (coreToL2 f) (coreToL2 (B a (Q a g)))) :=
      Finset.sum_congr rfl (fun a _ => congrArg₂ (· + ·) (hQ a f (B a g)) (hB a f (Q a g)))
    _ = (∫ x : Boson 2, inner ℂ (f x)
        (∑ a : SpinIndex, (Q a (B a g) x + B a (Q a g) x))) :=
      corePair_sum_integral f (fun a => Q a (B a g)) (fun a => B a (Q a g))
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact congrArg (inner ℂ (f x)) (hvalue x)

#check symmetricCore_sum_pairing

private theorem spinSum_add_transport
    (p q p' q' : SpinIndex → Fermion 2) {v : Fermion 2}
    (hp : ∀ a, p a = p' a) (hq : ∀ a, q a = q' a)
    (h : (∑ a : SpinIndex, (p' a + q' a)) = v) :
    (∑ a : SpinIndex, (p a + q a)) = v :=
  (Finset.sum_congr rfl (fun a _ => congrArg₂ (· + ·) (hp a) (hq a))).trans h

set_option maxHeartbeats 800000 in
private theorem originalRegulatedWeightedAnticommutator_apply (M : AlgebraData 2)
    {ε : ℝ} (hε : 0 < ε) (g : SmoothCore 2) (x : Boson 2) :
    (∑ a : SpinIndex, (M.charge a (originalRegulatedWeightedTau M hε a g) x +
      originalRegulatedWeightedTau M hε a (M.charge a g) x)) =
      originalRegulatedAnticommutatorValue M ε g x := by
  let p : SpinIndex → Fermion 2 :=
    fun a => M.charge a (originalRegulatedWeightedTau M hε a g) x
  let q : SpinIndex → Fermion 2 :=
    fun a => originalRegulatedWeightedTau M hε a (M.charge a g) x
  let p' : SpinIndex → Fermion 2 := fun a =>
    M.charge a (realCutoff (regulatedHardyWeight ε) (regulatedHardyWeight_contDiff hε)
      (originalFourPlaneTauCore M a g)) x
  let q' : SpinIndex → Fermion 2 := fun a =>
    (regulatedHardyWeight ε x : ℂ) • originalFourPlaneTauCore M a (M.charge a g) x
  have hp (a : SpinIndex) : p a = p' a :=
    congrArg (fun u : SmoothCore 2 => M.charge a u x)
      (originalRegulatedWeightedTau_core M hε a g)
  have hq (a : SpinIndex) : q a = q' a :=
    originalRegulatedWeightedTau_apply M hε a (M.charge a g) x
  have hpoint := originalRegulatedFourPlaneAnticommutator M hε g x
  have h := spinSum_add_transport p q p' q' hp hq hpoint
  exact h

#check originalRegulatedWeightedAnticommutator_apply

/-- Exact integrated pairing on the original full smooth core. -/
theorem originalRegulatedWeightedAnticommutatorPairing (M : AlgebraData 2) {ε : ℝ}
    (hε : 0 < ε) (f g : SmoothCore 2) :
    (∑ a : SpinIndex,
      (inner ℂ (coreToL2 (M.charge a f)) (coreToL2 (originalRegulatedWeightedTau M hε a g)) +
        inner ℂ (coreToL2 (originalRegulatedWeightedTau M hε a f)) (coreToL2 (M.charge a g)))) =
      ∫ x : Boson 2, inner ℂ (f x) (originalRegulatedAnticommutatorValue M ε g x) := by
  have h := symmetricCore_sum_pairing M.charge (originalRegulatedWeightedTau M hε)
    M.charge_symmetric (originalRegulatedWeightedTau_symmetric M hε) f g
    (originalRegulatedAnticommutatorValue M ε g)
    (originalRegulatedWeightedAnticommutator_apply M hε g)
  exact h

#print axioms originalRegulatedWeightedAnticommutatorPairing

private theorem complexSpinSum_pair_re (z w : SpinIndex → ℂ)
    (h : ∀ a, (w a).re = (z a).re) :
    (∑ a : SpinIndex, (z a + w a)).re = 2 * ∑ a : SpinIndex, (z a).re := by
  have hsum := map_sum Complex.reCLM (fun a => z a + w a) (Finset.univ : Finset SpinIndex)
  simp only [Complex.reCLM_apply, Complex.add_re] at hsum
  rw [hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [h a, two_mul]

/-- The two mixed terms pair to twice the real part on the diagonal. -/
theorem originalRegulatedWeightedAnticommutator_diagonal_re (M : AlgebraData 2) {ε : ℝ}
    (hε : 0 < ε) (f : SmoothCore 2) :
    (∫ x : Boson 2, inner ℂ (f x) (originalRegulatedAnticommutatorValue M ε f x)).re =
      2 * ∑ a : SpinIndex,
        (inner ℂ (coreToL2 (M.charge a f)) (coreToL2 (originalRegulatedWeightedTau M hε a f))).re := by
  rw [← originalRegulatedWeightedAnticommutatorPairing M hε f f]
  let z : SpinIndex → ℂ := fun a =>
    inner ℂ (coreToL2 (M.charge a f)) (coreToL2 (originalRegulatedWeightedTau M hε a f))
  let w : SpinIndex → ℂ := fun a =>
    inner ℂ (coreToL2 (originalRegulatedWeightedTau M hε a f)) (coreToL2 (M.charge a f))
  have hz (a : SpinIndex) : (w a).re = (z a).re :=
    inner_re_symm (𝕜 := ℂ) (coreToL2 (originalRegulatedWeightedTau M hε a f))
      (coreToL2 (M.charge a f))
  have h := complexSpinSum_pair_re z w hz
  exact h

#print axioms originalRegulatedWeightedAnticommutator_diagonal_re
end
end FCP.BFSSP3AuxHardyG18HBD38
