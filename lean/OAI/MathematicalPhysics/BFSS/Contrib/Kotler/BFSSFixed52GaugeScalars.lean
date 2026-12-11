import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52PolynomialCores
import Mathlib.LinearAlgebra.Matrix.Trace
import Batteries.Tactic.OpenPrivate

/-! Exact scalar identities via the spatial row Gram, without changing the frozen polynomial. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
noncomputable section
open OAI.BFSSQuantum
open scoped BigOperators Matrix

open private gram in invariantU

def coordinateMatrix (x : TrialCoordinates) : Matrix SpaceIndex TrialColor ℝ :=
  Matrix.of x

def rowGramMatrix (x : TrialCoordinates) : Matrix SpaceIndex SpaceIndex ℝ :=
  coordinateMatrix x * (coordinateMatrix x).transpose

private def colorGramMatrix (x : TrialCoordinates) : Matrix TrialColor TrialColor ℝ :=
  (coordinateMatrix x).transpose * coordinateMatrix x

theorem rowGramMatrix_apply (x : TrialCoordinates) (i j : SpaceIndex) :
    rowGramMatrix x i j = ∑ a : TrialColor, x i a * x j a := rfl

private theorem colorGramMatrix_apply (x : TrialCoordinates) (a b : TrialColor) :
    colorGramMatrix x a b = gram x a b := rfl

private theorem colorGramMatrix_symm (x : TrialCoordinates) (a b : TrialColor) :
    colorGramMatrix x a b = colorGramMatrix x b a := by
  rw [colorGramMatrix_apply, colorGramMatrix_apply]
  unfold gram
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem invariantS_eq_rowTrace (x : TrialCoordinates) :
    invariantS x = Matrix.trace (rowGramMatrix x) := by
  simp only [invariantS, Matrix.trace, Matrix.diag_apply, rowGramMatrix_apply, pow_two]

private theorem trace_color_eq_row (x : TrialCoordinates) :
    Matrix.trace (colorGramMatrix x) = Matrix.trace (rowGramMatrix x) :=
  Matrix.trace_mul_comm _ _

private theorem trace_color_square_eq_row_square (x : TrialCoordinates) :
    Matrix.trace (colorGramMatrix x * colorGramMatrix x) =
      Matrix.trace (rowGramMatrix x * rowGramMatrix x) := by
  let A := coordinateMatrix x
  change Matrix.trace ((A.transpose * A) * (A.transpose * A)) =
    Matrix.trace ((A * A.transpose) * (A * A.transpose))
  calc
    _ = Matrix.trace (A.transpose * (A * (A.transpose * A))) := by
      rw [Matrix.mul_assoc]
    _ = Matrix.trace ((A * (A.transpose * A)) * A.transpose) :=
      Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((A * A.transpose) * (A * A.transpose)) := by
      simp only [Matrix.mul_assoc]

private theorem three_color_minor_identity (G : Matrix TrialColor TrialColor ℝ)
    (h : ∀ a b, G a b = G b a) :
    2 * (∑ a : TrialColor, ∑ b ∈ Finset.Ioi a,
      (G a a * G b b - G a b ^ 2)) =
      Matrix.trace G ^ 2 - Matrix.trace (G * G) := by
  have h0 : Finset.Ioi (0 : TrialColor) = {1, 2} := by decide
  have h1 : Finset.Ioi (1 : TrialColor) = {2} := by decide
  have h2 : Finset.Ioi (2 : TrialColor) = ∅ := by decide
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, h0, h1, h2,
    Finset.sum_insert (by decide : (1 : TrialColor) ∉ ({2} : Finset TrialColor)),
    Finset.sum_singleton, Finset.sum_empty, h 1 0, h 2 0, h 2 1]
  ring

theorem twice_invariantU_eq_rowTrace (x : TrialCoordinates) :
    2 * invariantU x = Matrix.trace (rowGramMatrix x) ^ 2 -
      Matrix.trace (rowGramMatrix x * rowGramMatrix x) := by
  have h := three_color_minor_identity (colorGramMatrix x) (colorGramMatrix_symm x)
  rw [trace_color_eq_row, trace_color_square_eq_row_square] at h
  simpa only [colorGramMatrix_apply, invariantU] using h

theorem scalar_invariants_of_rowGram_eq {x y : TrialCoordinates}
    (h : rowGramMatrix y = rowGramMatrix x) :
    invariantS y = invariantS x ∧ invariantU y = invariantU x := by
  constructor
  · rw [invariantS_eq_rowTrace, invariantS_eq_rowTrace, h]
  · have hu := twice_invariantU_eq_rowTrace y
    rw [h, ← twice_invariantU_eq_rowTrace x] at hu
    linarith only [hu]

#print axioms rowGramMatrix_apply
#print axioms invariantS_eq_rowTrace
#print axioms twice_invariantU_eq_rowTrace
#print axioms scalar_invariants_of_rowGram_eq

end
end FCP.BFSSFixed52
