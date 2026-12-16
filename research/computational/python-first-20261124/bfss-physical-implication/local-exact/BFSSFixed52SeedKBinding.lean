import diagnostics.Fixed52ExchangeChunks.GaugeBinding
import diagnostics.BFSSFixed52PackedSeedAudit
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52PolynomialCores
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0B3BR2OriginalSignedWitnessCovariance

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52SeedKBinding
noncomputable section

open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSFixed52Independent
open FCP.BFSSFixed52NativeBinding FCP.BFSSFixed52GaugeBinding
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.BFSSSU2GaugeG4H
open FCP.BFSSSU2GaugeG4E FCP.BFSSSU2
open FCP.BFSSHPCARTL0B3AR3 FCP.BFSSHPCARTL0B3BR2
open FCP.BFSSMSYPackedBilinear FCP.BFSSMSYNormalizedToggle
open scoped BigOperators

theorem originalSeed_eq_scaled_frozen :
    originalFixed52Seed = (1 / Real.sqrt 8072064 : ℝ) • frozenFiber := rfl

theorem originalSeed_actualGauge_fixed (g : GaugeGroup 2) :
    pairedGaugeData.fermion g originalFixed52Seed = originalFixed52Seed := by
  rw [originalSeed_eq_scaled_frozen]
  simp only [← Complex.coe_smul, map_smul, frozenFiber_actualGauge_fixed]

private abbrev Op := Fermion 2 →L[ℂ] Fermion 2

-- Keep the gamma and theta data abstract during the ordered spin sums.
def spinPair (M : AlgebraData 2) (i : SpaceIndex) (b c : Fin 3) : Op :=
  ∑ α : SpinIndex, ∑ β : SpinIndex, (M.gamma i α β : ℂ) •
    (Complex.I • (M.theta α b * M.theta β c))

private theorem gamma_swap (M : AlgebraData 2) (i : SpaceIndex) (α β : SpinIndex) :
    M.gamma i β α = M.gamma i α β := by
  have h := congrArg (fun A : GammaMatrix => A α β) (M.gamma_symmetric i)
  exact h

private theorem theta_reverse (M : AlgebraData 2) (α β : SpinIndex)
    (b c : Fin 3) (hbc : b ≠ c) :
    M.theta β c * M.theta α b = -(M.theta α b * M.theta β c) := by
  rw [eq_neg_iff_add_eq_zero]
  have h := M.theta_CAR β α c b
  rw [ite_eq_right (fun h => hbc h.2.symm)] at h
  exact h.trans (by simp)

theorem spinPair_reverse (M : AlgebraData 2) (i : SpaceIndex) (b c : Fin 3)
    (hbc : b ≠ c) : spinPair M i c b = -spinPair M i b c := by
  unfold spinPair
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  rw [gamma_swap M i α β, theta_reverse M α β b c hbc, smul_neg, smul_neg]

private theorem normalized_pair (A B : Op) :
    ((Real.sqrt 2 : ℝ) • A) * ((Real.sqrt 2 : ℝ) • B) =
      (2 : ℂ) • (A * B) := by
  apply ContinuousLinearMap.ext
  intro v
  change ((majoranaNormalization • A) * (majoranaNormalization • B)) v =
    (2 : ℂ) • (A * B) v
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  simp only [_root_.smul_apply, map_smul, smul_smul, normalization_square]

theorem originalTrialK_eq_twice_spinPair (M : AlgebraData 2) (a : Fin 3)
    (i : SpaceIndex) :
    originalTrialK M a i = (2 : ℂ) • spinPair M i (a + 1) (a + 2) := by
  unfold originalTrialK spinPair
  simp only [normalized_pair, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  congr 1
  ring

private theorem epsilon_cyclic_pair {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Fin 3 → Fin 3 → V) (h : ∀ b c : Fin 3, b ≠ c → T c b = -T b c)
    (a : Fin 3) :
    (∑ b : Fin 3, ∑ c : Fin 3, (epsilon3 a b c : ℂ) • T b c) =
      (2 : ℂ) • T (a + 1) (a + 2) := by
  have h01 := h 0 1 (by decide)
  have h12 := h 1 2 (by decide)
  have h20 := h 2 0 (by decide)
  have hscale (v : V) : (2 : ℂ) • v = v + v := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
  fin_cases a
  · change (∑ b : Fin 3, ∑ c : Fin 3, (epsilon3 0 b c : ℂ) • T b c) = (2 : ℂ) • T 1 2
    simp [Fin.sum_univ_three, epsilon3, h12, hscale]
  · change (∑ b : Fin 3, ∑ c : Fin 3, (epsilon3 1 b c : ℂ) • T b c) = (2 : ℂ) • T 2 0
    simp [Fin.sum_univ_three, epsilon3, h20, hscale]
  · change (∑ b : Fin 3, ∑ c : Fin 3, (epsilon3 2 b c : ℂ) • T b c) = (2 : ℂ) • T 0 1
    simp [Fin.sum_univ_three, epsilon3, h01, hscale]

theorem originalTrialK_signed (M : AlgebraData 2) (a : Fin 3) (i : SpaceIndex) :
    originalTrialK M a i =
      ∑ b : Fin 3, ∑ c : Fin 3, (epsilon3 a b c : ℂ) • spinPair M i b c := by
  rw [originalTrialK_eq_twice_spinPair]
  exact (epsilon_cyclic_pair (spinPair M i) (spinPair_reverse M i) a).symm

-- Forward covariance of the raw ordered spin pair. The two-input
-- expansion is the previously qualified ART plane-product calculation.
private theorem thetaPair_forward
    (g : GaugeGroup 2) (α β : SpinIndex) (b c : Fin 3) (v : Fermion 2) :
    fermionGaugeUnitaryHom g ((Complex.I •
      (pairedAlgebraData.theta α b * pairedAlgebraData.theta β c)) v) =
      ∑ B : Fin 3, ∑ C : Fin 3, (colorCoeff g B b * colorCoeff g C c) •
        ((Complex.I • (pairedAlgebraData.theta α B * pairedAlgebraData.theta β C))
          (fermionGaugeUnitaryHom g v)) := by
  let U := fermionGaugeUnitaryHom g
  let A : Op := ∑ B : Fin 3, colorCoeff g B b • pairedAlgebraData.theta α B
  let D : Op := ∑ C : Fin 3, colorCoeff g C c • pairedAlgebraData.theta β C
  have ha (w : Fermion 2) : A w = ∑ B : Fin 3,
      colorCoeff g B b • pairedAlgebraData.theta α B w := by
    simp only [A, sum_apply, smul_apply]
  have hd (w : Fermion 2) : D w = ∑ C : Fin 3,
      colorCoeff g C c • pairedAlgebraData.theta β C w := by
    simp only [D, sum_apply, smul_apply]
  have hu (s : SpinIndex) (d : Fin 3) (w : Fermion 2) :
      U (pairedAlgebraData.theta s d w) =
        ∑ E : Fin 3, colorCoeff g E d • pairedAlgebraData.theta s E (U w) :=
    pairedAlgebraData_fermion_adjoint g s d w
  simp only [smul_apply, mul_apply_eq_comp, map_smul]
  change Complex.I • U (pairedAlgebraData.theta α b (pairedAlgebraData.theta β c v)) = _
  rw [hu α b, hu β c, ← hd, ← ha]
  exact planeProduct_eval_color_sum (pairedAlgebraData.theta α) (pairedAlgebraData.theta β)
    A D (fun B => colorCoeff g B b) (fun C => colorCoeff g C c) ha hd (U v)

-- Distribute the scalar spin coefficients before changing finite-sum order.
private theorem spinPair_forward_generic
    (U : Fermion 2 ≃ₗᵢ[ℂ] Fermion 2) (P : SpinIndex → SpinIndex → Fin 3 → Fin 3 → Op)
    (q : SpinIndex → SpinIndex → ℂ) (R : Fin 3 → Fin 3 → ℂ)
    (h : ∀ α β b c v, U (P α β b c v) =
      ∑ B : Fin 3, ∑ C : Fin 3, (R B b * R C c) • P α β B C (U v))
    (b c : Fin 3) (v : Fermion 2) :
    U ((∑ α : SpinIndex, ∑ β : SpinIndex, q α β • P α β b c) v) =
      ∑ B : Fin 3, ∑ C : Fin 3, (R B b * R C c) •
        ((∑ α : SpinIndex, ∑ β : SpinIndex, q α β • P α β B C) (U v)) := by
  simp only [sum_apply, smul_apply, map_sum, map_smul, h, Finset.smul_sum, smul_smul]
  calc
    _ = ∑ α : SpinIndex, ∑ B : Fin 3, ∑ β : SpinIndex, ∑ C : Fin 3,
      (q α β * (R B b * R C c)) • P α β B C (U v) := by
      apply Finset.sum_congr rfl
      intro α _
      exact Finset.sum_comm
    _ = ∑ B : Fin 3, ∑ α : SpinIndex, ∑ β : SpinIndex, ∑ C : Fin 3,
      (q α β * (R B b * R C c)) • P α β B C (U v) := Finset.sum_comm
    _ = ∑ B : Fin 3, ∑ α : SpinIndex, ∑ C : Fin 3, ∑ β : SpinIndex,
      (q α β * (R B b * R C c)) • P α β B C (U v) := by
      apply Finset.sum_congr rfl
      intro B _
      apply Finset.sum_congr rfl
      intro α _
      exact Finset.sum_comm
    _ = ∑ B : Fin 3, ∑ C : Fin 3, ∑ α : SpinIndex, ∑ β : SpinIndex,
      (q α β * (R B b * R C c)) • P α β B C (U v) := by
      apply Finset.sum_congr rfl
      intro B _
      exact Finset.sum_comm
    _ = _ := by
      simp only [mul_comm (q _ _) (R _ _ * R _ _)]

-- Keep source-field reduction out of the large sum transport elaboration.
private theorem spinPair_forward_of_pairs
    (M : AlgebraData 2) (U : Fermion 2 ≃ₗᵢ[ℂ] Fermion 2)
    (R : Fin 3 → Fin 3 → ℂ)
    (h : ∀ (α β : SpinIndex) (b c : Fin 3) (v : Fermion 2),
      U ((Complex.I • (M.theta α b * M.theta β c)) v) =
        ∑ B : Fin 3, ∑ C : Fin 3, (R B b * R C c) •
          ((Complex.I • (M.theta α B * M.theta β C)) (U v)))
    (i : SpaceIndex) (b c : Fin 3) (v : Fermion 2) :
    U (spinPair M i b c v) =
      ∑ B : Fin 3, ∑ C : Fin 3, (R B b * R C c) •
        spinPair M i B C (U v) := by
  unfold spinPair
  exact spinPair_forward_generic U
    (fun α β b c => Complex.I • (M.theta α b * M.theta β c))
    (fun α β => (M.gamma i α β : ℂ)) R h b c v

-- Adapt the signed ART transport on abstract operators, before inserting
-- the spin sums or reducing the concrete epsilon coefficients.
private theorem signedColor_forward
    (U : Fermion 2 ≃ₗᵢ[ℂ] Fermion 2)
    (P : Fin 3 → Fin 3 → Op) (e : Fin 3 → Fin 3 → Fin 3 → ℂ)
    (R : Fin 3 → Fin 3 → ℂ)
    (hp : ∀ (b c : Fin 3) (w : Fermion 2),
      U (P b c w) = ∑ B : Fin 3, ∑ C : Fin 3,
        (R B b * R C c) • P B C (U w))
    (he : ∀ a B C : Fin 3,
      (∑ b : Fin 3, ∑ c : Fin 3, e a b c * (R B b * R C c)) =
        ∑ A : Fin 3, R A a * e A B C)
    (a : Fin 3) (v : Fermion 2) :
    U (∑ b : Fin 3, ∑ c : Fin 3, e a b c • P b c v) =
      ∑ A : Fin 3, R A a •
        (∑ B : Fin 3, ∑ C : Fin 3, e A B C • P B C (U v)) := by
  exact orderedWitness_transport_eval U P e R hp he a v

private theorem originalTrialK_signed_eval (M : AlgebraData 2)
    (a : Fin 3) (i : SpaceIndex) (v : Fermion 2) :
    originalTrialK M a i v =
      ∑ b : Fin 3, ∑ c : Fin 3, epsilonCoeff a b c • spinPair M i b c v := by
  rw [originalTrialK_signed]
  simp only [sum_apply, smul_apply, epsilonCoeff]

-- The remaining consumer needs these named interfaces, not their bodies.
attribute [local irreducible] spinPair epsilonCoeff

private theorem originalTrialK_forward_of_pairs
    (M : AlgebraData 2) (U : Fermion 2 ≃ₗᵢ[ℂ] Fermion 2)
    (R : Fin 3 → Fin 3 → ℂ)
    (h : ∀ (α β : SpinIndex) (b c : Fin 3) (v : Fermion 2),
      U ((Complex.I • (M.theta α b * M.theta β c)) v) =
        ∑ B : Fin 3, ∑ C : Fin 3, (R B b * R C c) •
          ((Complex.I • (M.theta α B * M.theta β C)) (U v)))
    (he : ∀ a B C : Fin 3,
      (∑ b : Fin 3, ∑ c : Fin 3, epsilonCoeff a b c * (R B b * R C c)) =
        ∑ A : Fin 3, R A a * epsilonCoeff A B C)
    (a : Fin 3) (i : SpaceIndex) (v : Fermion 2) :
    U (originalTrialK M a i v) =
      ∑ A : Fin 3, R A a • originalTrialK M A i (U v) := by
  have hp (b c : Fin 3) (w : Fermion 2) :
      U (spinPair M i b c w) =
        ∑ B : Fin 3, ∑ C : Fin 3, (R B b * R C c) •
          spinPair M i B C (U w) :=
    spinPair_forward_of_pairs M U R h i b c w
  calc
    U (originalTrialK M a i v) =
        U (∑ b : Fin 3, ∑ c : Fin 3, epsilonCoeff a b c • spinPair M i b c v) :=
      congrArg (fun w : Fermion 2 => U w) (originalTrialK_signed_eval M a i v)
    _ = ∑ A : Fin 3, R A a •
          (∑ B : Fin 3, ∑ C : Fin 3, epsilonCoeff A B C • spinPair M i B C (U v)) :=
      signedColor_forward U (spinPair M i) epsilonCoeff R hp he a v
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A _
      rw [← originalTrialK_signed_eval M A i (U v)]

attribute [local irreducible] pairedAlgebraData

theorem originalTrialK_actualGauge_forward (g : GaugeGroup 2) (a : Fin 3)
    (i : SpaceIndex) (v : Fermion 2) :
    pairedGaugeData.fermion g (originalTrialK pairedAlgebraData a i v) =
      ∑ A : Fin 3, colorCoeff g A a •
        originalTrialK pairedAlgebraData A i (pairedGaugeData.fermion g v) := by
  rw [pairedGaugeData_fermion_exact]
  exact originalTrialK_forward_of_pairs pairedAlgebraData
    (fermionGaugeUnitaryHom g) (colorCoeff g)
    (thetaPair_forward g) (originalEpsilonPair_complex g) a i v

#print axioms originalSeed_eq_scaled_frozen
#print axioms originalSeed_actualGauge_fixed
#print axioms spinPair_reverse
#print axioms originalTrialK_eq_twice_spinPair
#print axioms originalTrialK_signed
#print axioms originalTrialK_actualGauge_forward

end
end FCP.BFSSFixed52SeedKBinding
