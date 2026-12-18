import diagnostics.Fixed52ExchangeChunks.TrialIntegrability

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52ChargeOutput
noncomputable section

open OAI OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSFixed52 FCP.BFSSFixed52PolynomialDerivative FCP.BFSSFixed52TrialIntegrability
open FCP.BFSSMOLL2G0 FCP.BFSSMOLL2H0 FCP.BFSSMOLL2J0
open MeasureTheory Filter Metric
open scoped BigOperators

/-- Ordinary kinetic field, in the original basis and with the original coefficients. -/
def kineticField {N : ℕ} (M : AlgebraData N) (a : SpinIndex)
    (u : Boson N → Fermion N) (x : Boson N) : Fermion N :=
  ∑ i : SpaceIndex, ∑ A : ColorIndex N, ∑ b : SpinIndex,
    (-Complex.I * (M.gamma i a b : ℂ)) •
      M.theta b A (fderiv ℝ u x (EuclideanSpace.single (i, A) 1))

/-- Use the already established literal potential field, not a new potential. -/
def ordinaryChargeField {N : ℕ} (M : AlgebraData N) (a : SpinIndex)
    (u : Boson N → Fermion N) : Boson N → Fermion N :=
  kineticField M a u + potentialField M a u

theorem kineticField_core_apply {N : ℕ} (M : AlgebraData N) (a : SpinIndex)
    (f : SmoothCore N) (x : Boson N) :
    kineticField M a f x = kineticCore M a f x := by
  rw [kineticCore_apply]
  simp only [kineticField, coordinateDerivative_apply]

theorem ordinaryChargeField_core_apply {N : ℕ} (M : AlgebraData N) (a : SpinIndex)
    (f : SmoothCore N) (x : Boson N) :
    ordinaryChargeField M a f x = M.charge a f x := by
  rw [charge_apply_split]
  change kineticField M a f x + potentialField M a f x = _
  rw [kineticField_core_apply]

/-- Evaluate the L2 Fréchet derivative at a fixed direction by a bounded linear map. -/
theorem derivative_direction_memLp {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure E) (u : E → V) (hD : MemLp (fderiv ℝ u) 2 μ) (e : E) :
    MemLp (fun x => fderiv ℝ u x e) 2 μ :=
  hD.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ V e)

theorem kineticField_memLp {N : ℕ} (M : AlgebraData N) (a : SpinIndex)
    (u : Boson N → Fermion N)
    (hD : MemLp (fderiv ℝ u) 2 (volume : Measure (Boson N))) :
    MemLp (kineticField M a u) 2 volume := by
  unfold kineticField
  apply memLp_finsetSum _
  intro i _
  apply memLp_finsetSum _
  intro A _
  apply memLp_finsetSum _
  intro b _
  have he := derivative_direction_memLp volume u hD (EuclideanSpace.single (i, A) 1)
  have ht := he.continuousLinearMap_comp (M.theta b A)
  exact ht.const_smul (-Complex.I * (M.gamma i a b : ℂ))

private theorem coordinate_smul_real {N : ℕ} (t : ℝ) (x : Boson N)
    (i : SpaceIndex) (A : ColorIndex N) :
    coordinate i A (t • x) = t * coordinate i A x := rfl

/-- The original potential operator is exactly homogeneous of degree two. -/
theorem potentialOperator_smul {N : ℕ} (M : AlgebraData N) (a : SpinIndex)
    (t : ℝ) (x : Boson N) :
    potentialOperator M a (t • x) = (t : ℂ)^2 • potentialOperator M a x := by
  simp only [potentialOperator, coordinate_smul_real, Complex.ofReal_mul,
    Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro B _
  apply Finset.sum_congr rfl
  intro C _
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  ring

/-- Upgrade the existing ball bound to a global quadratic bound by homogeneity. -/
theorem potentialOperator_global_bound {N : ℕ} (M : AlgebraData N) (a : SpinIndex) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Boson N, ‖potentialOperator M a x‖ ≤ K * ‖x‖ ^ 2 := by
  obtain ⟨K,hK,hb⟩ := potentialOperator_ball_bound M a 1
  refine ⟨K,hK,fun x => ?_⟩
  by_cases hz : x = 0
  · subst x
    have h : potentialOperator M a (0 : Boson N) =
        (0 : ℂ) • potentialOperator M a (0 : Boson N) := by
      simpa using potentialOperator_smul M a 0 (0 : Boson N)
    have hn : ‖potentialOperator M a (0 : Boson N)‖ = 0 := by
      calc
        ‖potentialOperator M a (0 : Boson N)‖ =
            ‖(0 : ℂ) • potentialOperator M a (0 : Boson N)‖ :=
          congrArg (fun L : Fermion N →L[ℂ] Fermion N => ‖L‖) h
        _ = 0 := by rw [norm_smul, norm_zero, zero_mul]
    rw [hn]
    exact mul_nonneg hK (sq_nonneg _)
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    let y : Boson N := ‖x‖⁻¹ • x
    have hy : y ∈ closedBall (0 : Boson N) 1 := by
      rw [mem_closedBall, dist_zero_right]
      exact le_of_eq (norm_smul_inv_norm (𝕜 := ℝ) hz)
    have hxy : ‖x‖ • y = x := by
      dsimp only [y]
      rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    calc
      ‖potentialOperator M a x‖ = ‖((‖x‖ : ℂ)^2) • potentialOperator M a y‖ :=
        congrArg norm ((congrArg (potentialOperator M a) hxy.symm).trans
          (potentialOperator_smul M a ‖x‖ y))
      _ = ‖x‖ ^ 2 * ‖potentialOperator M a y‖ := by
        rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg x)]
      _ ≤ ‖x‖ ^ 2 * K := mul_le_mul_of_nonneg_left (hb y hy) (sq_nonneg _)
      _ = _ := mul_comm _ _

theorem potentialField_weighted_memLp {N : ℕ} (M : AlgebraData N) (a : SpinIndex)
    (u : Boson N → Fermion N) (hu : StronglyMeasurable u)
    (hw : MemLp (fun x : Boson N => ‖x‖ ^ 2 • u x) 2 volume) :
    MemLp (potentialField M a u) 2 volume := by
  obtain ⟨K,_hK,hb⟩ := potentialOperator_global_bound M a
  have hs := hw.norm.const_mul K
  apply hs.mono' (potentialField_stronglyMeasurable M a u hu).aestronglyMeasurable
  filter_upwards [] with x
  calc
    ‖potentialField M a u x‖ ≤ (K * ‖x‖ ^ 2) * ‖u x‖ :=
      (potentialOperator M a x).le_of_opNorm_le (hb x) (u x)
    _ = K * ‖‖x‖ ^ 2 • u x‖ := by
      rw [norm_smul_of_nonneg (sq_nonneg _), mul_assoc]

theorem ordinaryChargeField_memLp {N : ℕ} (M : AlgebraData N) (a : SpinIndex)
    (u : Boson N → Fermion N) (hu : StronglyMeasurable u)
    (hD : MemLp (fderiv ℝ u) 2 volume)
    (hw : MemLp (fun x : Boson N => ‖x‖ ^ 2 • u x) 2 volume) :
    MemLp (ordinaryChargeField M a u) 2 volume :=
  (kineticField_memLp M a u hD).add (potentialField_weighted_memLp M a u hu hw)

theorem originalGaussianTrial_charge_memLp (M : AlgebraData 2) (a : SpinIndex)
    (v : Fermion 2) :
    MemLp (ordinaryChargeField M a (originalGaussianTrial M v)) 2 volume :=
  ordinaryChargeField_memLp M a (originalGaussianTrial M v)
    (originalGaussianTrial_contDiff_one M v).continuous.stronglyMeasurable
    (originalGaussianTrial_fderiv_memLp M v) (originalGaussianTrial_quadratic_memLp M v)

def originalGaussianTrialChargeL2 (M : AlgebraData 2) (a : SpinIndex) (v : Fermion 2) : FullL2 2 :=
  (originalGaussianTrial_charge_memLp M a v).toLp
    (ordinaryChargeField M a (originalGaussianTrial M v))

theorem originalGaussianTrialChargeL2_ae (M : AlgebraData 2) (a : SpinIndex)
    (v : Fermion 2) :
    (originalGaussianTrialChargeL2 M a v : Boson 2 → Fermion 2) =ᵐ[volume]
      ordinaryChargeField M a (originalGaussianTrial M v) :=
  (originalGaussianTrial_charge_memLp M a v).coeFn_toLp

#print axioms kineticField_core_apply
#print axioms ordinaryChargeField_core_apply
#print axioms derivative_direction_memLp
#print axioms kineticField_memLp
#print axioms potentialOperator_smul
#print axioms potentialOperator_global_bound
#print axioms potentialField_weighted_memLp
#print axioms ordinaryChargeField_memLp
#print axioms originalGaussianTrial_charge_memLp
#print axioms originalGaussianTrialChargeL2_ae

end
end FCP.BFSSFixed52ChargeOutput
