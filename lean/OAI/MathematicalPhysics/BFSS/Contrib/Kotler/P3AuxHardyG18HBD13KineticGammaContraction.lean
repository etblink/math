import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD7RealPlaneRotations

/-! Orient the original gamma identity for the kinetic supercharge contraction. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD13
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18HBD3 FCP.BFSSP3AuxHardyG18HBD5 FCP.BFSSP3AuxHardyG18HBD7
open scoped BigOperators Matrix.Norms.Operator

private theorem exp_neg_angle_eq_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A.transpose = -A) (t : ℝ) :
    NormedSpace.exp ((-t) • A) = (NormedSpace.exp (t • A)).transpose := by
  have hscale : (-t) • A = (t • A).transpose := by
    rw [Matrix.transpose_smul, hA, smul_neg, neg_smul]
  exact (congrArg (fun B : Matrix n n ℝ => NormedSpace.exp B) hscale).trans
    (Matrix.exp_transpose (t • A))

theorem realSpatialPlaneRotation_neg (i : SpaceIndex) (t : ℝ) :
    realSpatialPlaneRotation i (-t) = (realSpatialPlaneRotation i t).transpose :=
  exp_neg_angle_eq_transpose (realSpatialPlaneGenerator i)
    (by simp only [realSpatialPlaneGenerator, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]) t

theorem realSpinPlaneRotation_neg (M : AlgebraData 2) (i : SpaceIndex) (t : ℝ) :
    realSpinPlaneRotation M i (-t) = (realSpinPlaneRotation M i t).transpose :=
  exp_neg_angle_eq_transpose (M.sourceSpinPlaneGenerator i 8)
    (M.sourceSpinPlaneGenerator_skew i 8) t

set_option maxRecDepth 4096 in
/-- The output spatial index is the row of the forward orbital matrix. -/
theorem kinetic_gamma_contraction (M : AlgebraData 2) (i : SpaceIndex)
    (hi : i ≠ 8) (t : ℝ) (j : SpaceIndex) :
    ((realSpinPlaneRotation M i t).transpose.map Complex.ofReal) * complexSourceGamma M j =
      (∑ k : SpaceIndex, (↑(realSpatialPlaneRotation i t j k) : ℂ) • complexSourceGamma M k) *
        ((realSpinPlaneRotation M i t).transpose.map Complex.ofReal) := by
  have h := finite_source_gamma_intertwining M i hi (-t) j
  simp only [← realSpinPlaneRotation_map M i (-t), ← realSpatialPlaneRotation_map i (-t),
    realSpinPlaneRotation_neg, realSpatialPlaneRotation_neg, Matrix.map_apply,
    Matrix.transpose_apply] at h
  exact h

#print axioms realSpatialPlaneRotation_neg
#print axioms realSpinPlaneRotation_neg
#print axioms kinetic_gamma_contraction
end
end FCP.BFSSP3AuxHardyG18HBD13
