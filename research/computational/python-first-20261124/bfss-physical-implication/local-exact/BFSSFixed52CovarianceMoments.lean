import BFSSFixed52CorrelatedStein

/-! FIXED52 W2 step 3 (owner option B): the square root drops out. If `Bᵀ * B = block K`,
then `B⁻¹ * (B⁻¹)ᵀ = block K⁻¹`, so the moment functional `P ↦ normalMoment (pull B⁻¹ P)`
used by `matrix_moment` and `weighted_reduction` obeys a recursion in `K⁻¹` alone:
rows are independent and each 3-vector has covariance `K⁻¹ / 2`. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace FCP.BFSSFixed52CovarianceMoments
open MvPolynomial
open scoped Matrix Kronecker
open FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52WeightedMoments FCP.BFSSFixed52Stein
open FCP.BFSSFixed52CorrelatedStein

theorem block_inv (K : Mat) : (block K)⁻¹ = block K⁻¹ := by
  unfold block
  rw [Matrix.inv_kronecker, inv_one]

theorem block_apply (K : Mat) (r s : Fin 9) (a b : Color) :
    block K (r, a) (s, b) = if r = s then K a b else 0 := by
  unfold block
  rw [Matrix.kronecker_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem inv_mul_inv_transpose {B : Matrix Index Index ℝ} {K : Mat} (hB : Bᵀ * B = block K) :
    B⁻¹ * B⁻¹ᵀ = block K⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, ← Matrix.mul_inv_rev, hB, block_inv]

theorem pull_one (T : Matrix Index Index ℝ) : pull T (1 : Poly) = 1 := by
  simp [pull]

/-- Normalization of the transported functional. -/
theorem covariance_moment_one (T : Matrix Index Index ℝ) : normalMoment (pull T 1) = 1 := by
  rw [pull_one, normalMoment_one]

/-- Moment recursion in the precision matrix alone: row `r`, color `a`. -/
theorem covariance_recursion {B : Matrix Index Index ℝ} {K : Mat} (hB : Bᵀ * B = block K)
    (r : Fin 9) (a : Color) (P : Poly) :
    normalMoment (pull B⁻¹ (X (r, a) * P)) =
      1 / 2 * ∑ b : Color, K⁻¹ a b * normalMoment (pull B⁻¹ (pderiv (r, b) P)) := by
  rw [correlated_stein, inv_mul_inv_transpose hB, Fintype.sum_prod_type]
  congr 1
  simp only [block_apply, ite_mul, zero_mul]
  rw [Fintype.sum_eq_single r (fun s hs => by simp [Ne.symm hs])]
  simp

#print axioms block_inv
#print axioms block_apply
#print axioms inv_mul_inv_transpose
#print axioms covariance_moment_one
#print axioms covariance_recursion

end FCP.BFSSFixed52CovarianceMoments
end
