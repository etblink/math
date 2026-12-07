import Mathlib.Analysis.InnerProductSpace.Positive
import FPQPositiveFactor

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct BigOperators

namespace FPQPositiveSqrt
open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A nonnegative diagonal in an orthonormal basis defines a positive operator. -/
theorem positive_diagonal {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ E) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (∑ i, d i • rankOne ℝ (e i) (e i)).IsPositive := by
  exact ContinuousLinearMap.isPositive_sum Finset.univ fun i _ =>
    (isPositive_rankOne_self (e i)).smul_of_nonneg (hd i)

/-- The diagonal operator acts on each basis vector by its designated eigenvalue. -/
theorem diagonal_apply_basis {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ E) (d : ι → ℝ) (i : ι) :
    (∑ j, d j • rankOne ℝ (e j) (e j)) (e i) = d i • e i := by
  classical
  simp only [_root_.sum_apply, ContinuousLinearMap.smul_apply, rankOne_apply]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq, e.norm_eq_one]
    simp
  · intro j _ hji
    rw [e.orthonormal.inner_eq_zero hji]
    simp
  · simp

/-- Existence of a positive square root, by finite-dimensional spectral diagonalization. -/
theorem exists_positive_square_root [CompleteSpace E] [FiniteDimensional ℝ E]
    (T : E →L[ℝ] E) (hT : T.IsPositive) :
    ∃ B : E →L[ℝ] E, B.IsPositive ∧ B.comp B = T := by
  classical
  let e := hT.isSymmetric.eigenvectorBasis (n := Module.finrank ℝ E) rfl
  let eigenvalues := hT.isSymmetric.eigenvalues (n := Module.finrank ℝ E) rfl
  let d : Fin (Module.finrank ℝ E) → ℝ := fun i => Real.sqrt (eigenvalues i)
  let B : E →L[ℝ] E := ∑ i, d i • rankOne ℝ (e i) (e i)
  have hd (i : Fin (Module.finrank ℝ E)) : 0 ≤ d i := Real.sqrt_nonneg _
  have hB : B.IsPositive := positive_diagonal e d hd
  have hBe (i : Fin (Module.finrank ℝ E)) : B (e i) = d i • e i :=
    diagonal_apply_basis e d i
  have hTe (i : Fin (Module.finrank ℝ E)) : T (e i) = eigenvalues i • e i :=
    hT.isSymmetric.apply_eigenvectorBasis rfl i
  have hds (i : Fin (Module.finrank ℝ E)) : d i * d i = eigenvalues i := by
    exact Real.mul_self_sqrt (hT.toLinearMap.nonneg_eigenvalues rfl i)
  refine ⟨B, hB, ?_⟩
  apply ContinuousLinearMap.coe_inj.mp
  apply e.toBasis.ext
  intro i
  change B (B (e i)) = T (e i)
  rw [hBe, map_smul, hBe, smul_smul, hds, hTe]

#print axioms FPQPositiveSqrt.positive_diagonal
#print axioms FPQPositiveSqrt.diagonal_apply_basis
#print axioms FPQPositiveSqrt.exists_positive_square_root
end FPQPositiveSqrt
