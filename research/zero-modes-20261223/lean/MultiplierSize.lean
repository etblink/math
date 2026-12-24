import CoreRotation

/-! LOCAL CANDIDATE, not qualified. The rotation multiplier acts pointwise, is symmetric, and satisfies the sharp bound
`Σ_α ‖Λ_α f x‖² ≤ (|x|²/32) ‖f x‖²`, for every `N`, every algebra datum and every pair `i, j`. -/
set_option autoImplicit false

namespace FCP.MultiplierSize
noncomputable section
open Matrix OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData OAI.BFSSGamma
open FCP.RotationMultiplier FCP.CoreRotation

variable {N : ℕ}

theorem sum_sq_eq_trace (A : Mat) : ∑ α, ∑ β, A α β ^ 2 = trace (Aᵀ * A) := by
  rw [Finset.sum_comm]
  simp only [trace, diag_apply, mul_apply, transpose_apply, sq]

/-- `Σ_m v_m M^m = (9/224) V G - (5/224) G V` with `V = Σ v_m γ^m`, `G = γ^iγ^j`. -/
theorem multiplier_combination (M : AlgebraData N) (i j : SpaceIndex) (v : SpaceIndex → ℝ) :
    ∑ m, v m • multiplier M.gamma i j m =
      (9 / 224 : ℝ) • (M.gammaLinear v * (M.gamma i * M.gamma j)) -
        (5 / 224 : ℝ) • (M.gamma i * M.gamma j * M.gammaLinear v) := by
  simp only [multiplier, gammaLinear, smul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum,
    smul_mul_assoc, mul_smul_comm]
  congr 1 <;> exact Finset.sum_congr rfl fun m _ => smul_comm _ _ _

theorem multiplier_size (M : AlgebraData N) (i j : SpaceIndex) (v : SpaceIndex → ℝ) :
    ∑ α, ∑ β, (∑ m, v m * multiplier M.gamma i j m α β) ^ 2 ≤ (1 / 16 : ℝ) * ∑ m, v m ^ 2 := by
  let V := M.gammaLinear v
  let G := M.gamma i * M.gamma j
  have hV : V * V = (∑ m, v m ^ 2) • (1 : Mat) := M.gammaLinear_sq v
  have hVs : Vᵀ = V := M.gammaLinear_symmetric v
  have hi := gamma_sq M.gamma M.gamma_clifford i
  have hj := gamma_sq M.gamma M.gamma_clifford j
  have hGt : Gᵀ = M.gamma j * M.gamma i := by
    simp only [G, transpose_mul, (M.gamma_symmetric i).eq, (M.gamma_symmetric j).eq]
  have hG1 : Gᵀ * G = 1 := by
    rw [hGt]; simp only [G]; rw [mul_assoc, ← mul_assoc (M.gamma i), hi, one_mul, hj]
  have hG2 : G * Gᵀ = 1 := by
    rw [hGt]; simp only [G]; rw [mul_assoc, ← mul_assoc (M.gamma j), hj, one_mul, hi]
  have ht : trace (1 : Mat) = 16 := by simp
  have e1 : ∑ α, ∑ β, (V * G) α β ^ 2 = 16 * ∑ m, v m ^ 2 := by
    rw [sum_sq_eq_trace, transpose_mul, hVs, trace_mul_comm, mul_assoc, ← mul_assoc G, hG2, one_mul, hV, trace_smul, ht,
      smul_eq_mul, mul_comm]
  have e2 : ∑ α, ∑ β, (G * V) α β ^ 2 = 16 * ∑ m, v m ^ 2 := by
    rw [sum_sq_eq_trace, transpose_mul, hVs, mul_assoc, ← mul_assoc Gᵀ, hG1, one_mul, hV, trace_smul, ht,
      smul_eq_mul, mul_comm]
  have e3 : ∀ α β, ∑ m, v m * multiplier M.gamma i j m α β = 9 / 224 * (V * G) α β - 5 / 224 * (G * V) α β := fun α β => by
    have h := congrArg (fun A : Mat => A α β) (multiplier_combination M i j v)
    simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] using h
  calc _ ≤ ∑ α, ∑ β, (9 / 3584 * (V * G) α β ^ 2 + 5 / 3584 * (G * V) α β ^ 2) := by
        refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
        rw [e3]
        nlinarith [sq_nonneg ((V * G) α β + (G * V) α β)]
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, e1, e2]; ring

/-- The coefficients of `Λ_α` at the point `x`. -/
def coefficient (M : AlgebraData N) (i j : SpaceIndex) (α : SpinIndex) (x : Boson N) (s : SpinIndex × ColorIndex N) : ℝ :=
  ∑ m, x (m, s.2) * multiplier M.gamma i j m α s.1

theorem rotationMultiplier_apply (M : AlgebraData N) (i j : SpaceIndex) (α : SpinIndex) (f : SmoothCore N) (x : Boson N) :
    rotationMultiplier M i j α f x = M.cliffordLinear (coefficient M i j α x) (f x) := by
  have h1 : rotationMultiplier M i j α f x = ∑ s : SpinIndex × ColorIndex N, ∑ m,
      ((multiplier M.gamma i j m α s.1 : ℝ) : ℂ) • M.theta s.1 s.2 ((x (m, s.2) : ℂ) • f x) := by
    simp only [rotationMultiplier, FCP.RotationAlgebra.Lam, FCP.RotationAlgebra.mult, Finset.mul_sum, mul_smul_comm]
    simp only [LinearMap.sum_apply, _root_.sum_apply]
    rfl
  rw [h1]
  simp only [cliffordLinear, _root_.sum_apply, IsSMulApply.smul_apply, coefficient]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [map_smul, smul_smul, ← Finset.sum_smul, Complex.ofReal_sum, Complex.ofReal_mul]
  congr 1
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

theorem boson_norm_sq (x : Boson N) : ‖x‖ ^ 2 = ∑ A, ∑ m, x (m, A) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Real.norm_eq_abs, sq_abs]

/-- **`Σ_α ‖Λ_α f x‖² ≤ (|x|²/32) ‖f x‖²`.** -/
theorem rotationMultiplier_bound (M : AlgebraData N) (i j : SpaceIndex) (f : SmoothCore N) (x : Boson N) :
    ∑ α, ‖rotationMultiplier M i j α f x‖ ^ 2 ≤ ‖x‖ ^ 2 / 32 * ‖f x‖ ^ 2 := by
  simp only [rotationMultiplier_apply, M.cliffordLinear_norm_sq, ← Finset.sum_mul, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h : ∑ α, ∑ s : SpinIndex × ColorIndex N, coefficient M i j α x s ^ 2 =
      ∑ A, ∑ α, ∑ β, (∑ m, x (m, A) * multiplier M.gamma i j m α β) ^ 2 := by
    simp only [Fintype.sum_prod_type, coefficient]
    exact FCP.RotationAlgebra.move _
  rw [h]
  have h2 := Finset.sum_le_sum fun A (_ : A ∈ Finset.univ) => multiplier_size M i j fun m => x (m, A)
  rw [← Finset.mul_sum, ← boson_norm_sq] at h2
  linarith

/-- `Λ_α` is symmetric at each point. -/
theorem rotationMultiplier_pointwise_symmetric (M : AlgebraData N) (i j : SpaceIndex) (α : SpinIndex) (f g : SmoothCore N)
    (x : Boson N) : inner ℂ (rotationMultiplier M i j α f x) (g x) = inner ℂ (f x) (rotationMultiplier M i j α g x) := by
  rw [rotationMultiplier_apply, rotationMultiplier_apply]
  exact (M.cliffordLinear_selfAdjoint _).isSymmetric _ _

theorem rotationMultiplier_symmetric (M : AlgebraData N) (i j : SpaceIndex) (α : SpinIndex) :
    CoreSymmetric (rotationMultiplier M i j α) := fun f g => by
  rw [coreToL2_inner, coreToL2_inner]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x =>
    rotationMultiplier_pointwise_symmetric M i j α f g x)

/-- `J_ij` is symmetric on the core, because it is a sum of anticommutators of symmetric operators. -/
theorem rotation_symmetric (M : AlgebraData N) {i j : SpaceIndex} (hij : i ≠ j) :
    CoreSymmetric (rotation M i j) := fun f g => by
  rw [rotation_eq_charge_anticommutators M hij, rotation_eq_charge_anticommutators M hij]
  simp only [map_sum, map_add, sum_inner, inner_sum, inner_add_left, inner_add_right]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [M.charge_symmetric α, rotationMultiplier_symmetric M i j α, rotationMultiplier_symmetric M i j α, M.charge_symmetric α,
    add_comm]

#print axioms multiplier_size
#print axioms rotationMultiplier_apply
#print axioms rotationMultiplier_bound
#print axioms rotationMultiplier_symmetric
#print axioms rotation_symmetric
end
end FCP.MultiplierSize
