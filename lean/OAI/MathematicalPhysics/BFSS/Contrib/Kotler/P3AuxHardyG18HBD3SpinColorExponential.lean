import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD1OriginalScaledCommutator
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Identify the blocks of the original plane coefficient exponential. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD3
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSSource48NormalizedFockGamma
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD1

open scoped Matrix.Norms.Operator in
private theorem reindex_exp {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e : m ≃ n) (C : Matrix m m ℂ) :
    Matrix.reindexRingEquiv ℂ e (NormedSpace.exp C) =
      NormedSpace.exp (Matrix.reindexRingEquiv ℂ e C) := by
  let r := (Matrix.reindexRingEquiv ℂ e).toRingHom
  have hr : Continuous r :=
    continuous_matrix fun i j => continuous_id.matrix_elem (e.symm i) (e.symm j)
  let +nondep : NormedAlgebra ℚ ℂ := NormedAlgebra.restrictScalars ℚ ℂ ℂ
  let hcomplete : CompleteSpace (Matrix m m ℂ) :=
    inferInstanceAs (CompleteSpace (m → m → ℂ))
  exact NormedSpace.map_exp r hr C

/-- The single-color block, with the same angle and coefficient conversion as D1. -/
def spinPlaneCoefficient (M : AlgebraData 2) (i : SpaceIndex) (t : ℝ) :
    Matrix SpinIndex SpinIndex ℂ :=
  (t : ℂ) • (M.sourceSpinPlaneGenerator i 8).map Complex.ofReal

theorem planeCoefficients_reindex (M : AlgebraData 2) (i : SpaceIndex) (t : ℝ) :
    Matrix.reindexRingEquiv ℂ pairedLabelEquiv.symm (planeCoefficients M i t) =
      Matrix.blockDiagonal (fun _ : ColorIndex 2 => spinPlaneCoefficient M i t) := by
  apply Matrix.ext
  rintro ⟨a, A⟩ ⟨b, B⟩
  change (t : ℂ) • Complex.ofReal
      (planeMatrix M i (pairedLabelEquiv (a, A)) (pairedLabelEquiv (b, B))) = _
  rw [planeMatrix_paired_entry, Matrix.blockDiagonal_apply]
  by_cases h : A = B
  · simp only [ite_eq_left h, spinPlaneCoefficient, Matrix.smul_apply, Matrix.map_apply]
  · simp only [ite_eq_right h, Complex.ofReal_zero, smul_zero]

open scoped Matrix.Norms.Operator in
theorem plane_exp_paired_entry (M : AlgebraData 2) (i : SpaceIndex) (t : ℝ)
    (a b : SpinIndex) (A B : ColorIndex 2) :
    NormedSpace.exp (planeCoefficients M i t) (pairedLabelEquiv (a, A)) (pairedLabelEquiv (b, B)) =
      if A = B then (NormedSpace.exp (spinPlaneCoefficient M i t)) a b else 0 := by
  have h :
      Matrix.reindexRingEquiv ℂ pairedLabelEquiv.symm (NormedSpace.exp (planeCoefficients M i t)) =
        Matrix.blockDiagonal (fun _ : ColorIndex 2 => NormedSpace.exp (spinPlaneCoefficient M i t)) := by
    rw [reindex_exp, planeCoefficients_reindex, Matrix.exp_blockDiagonal]
    let +nondep : NormedAlgebra ℚ ℂ := NormedAlgebra.restrictScalars ℚ ℂ ℂ
    let hcomplete : CompleteSpace (Matrix SpinIndex SpinIndex ℂ) :=
      inferInstanceAs (CompleteSpace (SpinIndex → SpinIndex → ℂ))
    exact congrArg
      (fun v : ColorIndex 2 → Matrix SpinIndex SpinIndex ℂ => Matrix.blockDiagonal v)
      (Pi.exp_def (fun _ : ColorIndex 2 => spinPlaneCoefficient M i t))
  have hentry := congrArg
    (fun C : Matrix (SpinIndex × ColorIndex 2) (SpinIndex × ColorIndex 2) ℂ => C (a, A) (b, B)) h
  change NormedSpace.exp (planeCoefficients M i t)
    (pairedLabelEquiv (a, A)) (pairedLabelEquiv (b, B)) = _ at hentry
  simpa only [Matrix.blockDiagonal_apply] using hentry

#print axioms planeCoefficients_reindex
#print axioms plane_exp_paired_entry
end
end FCP.BFSSP3AuxHardyG18HBD3
