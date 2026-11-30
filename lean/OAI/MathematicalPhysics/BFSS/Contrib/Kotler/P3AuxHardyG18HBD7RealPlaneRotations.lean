import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD5SourceGammaIntertwining
import Mathlib.Analysis.Complex.Basic

/-! Recover the real orthogonal factors of the original complex plane identities. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD7
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18HBD3 FCP.BFSSP3AuxHardyG18HBD5
open scoped Matrix.Norms.Operator

private theorem exp_orthogonal_of_skew {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.transpose = -A) :
    (NormedSpace.exp A).transpose * NormedSpace.exp A = 1 ∧
      NormedSpace.exp A * (NormedSpace.exp A).transpose = 1 := by
  have hT : (NormedSpace.exp A).transpose = NormedSpace.exp (-A) :=
    (Matrix.exp_transpose A).symm.trans (congrArg (fun B : Matrix ι ι ℝ => NormedSpace.exp B) hA)
  constructor
  · rw [hT, ← Matrix.exp_add_of_commute (-A) A (Commute.refl A).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  · rw [hT, ← Matrix.exp_add_of_commute A (-A) (Commute.refl A).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]

private theorem complexify_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    (NormedSpace.exp A).map Complex.ofReal = NormedSpace.exp (A.map Complex.ofReal) := by
  let f : Matrix ι ι ℝ →+* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix
  have hf : Continuous f := by
    change Continuous (fun B : Matrix ι ι ℝ => B.map Complex.ofReal)
    exact continuous_id.matrix_map Complex.continuous_ofReal
  let hcomplete : CompleteSpace (Matrix ι ι ℝ) :=
    inferInstanceAs (CompleteSpace (ι → ι → ℝ))
  exact NormedSpace.map_exp f hf A

private theorem complexify_smul {ι : Type*} (t : ℝ) (A : Matrix ι ι ℝ) :
    (t • A).map Complex.ofReal = (t : ℂ) • A.map Complex.ofReal := by
  apply Matrix.ext
  intro a b
  change (↑(t * A a b) : ℂ) = (t : ℂ) * (↑(A a b) : ℂ)
  exact Complex.ofReal_mul _ _

def realSpatialPlaneGenerator (i : SpaceIndex) : Matrix SpaceIndex SpaceIndex ℝ :=
  Matrix.single i 8 1 - Matrix.single 8 i 1

private theorem realSpatialPlaneGenerator_skew (i : SpaceIndex) :
    (realSpatialPlaneGenerator i).transpose = -realSpatialPlaneGenerator i := by
  simp only [realSpatialPlaneGenerator, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]

private theorem realSpatialPlaneGenerator_map (i : SpaceIndex) :
    (realSpatialPlaneGenerator i).map Complex.ofReal = spatialPlaneGenerator i := by
  let f : Matrix SpaceIndex SpaceIndex ℝ →+* Matrix SpaceIndex SpaceIndex ℂ :=
    Complex.ofRealHom.mapMatrix
  change f (Matrix.single i 8 1 - Matrix.single 8 i 1) = _
  rw [map_sub f]
  change (Matrix.single i 8 (1 : ℝ)).map Complex.ofRealHom -
    (Matrix.single 8 i (1 : ℝ)).map Complex.ofRealHom = _
  simp only [Matrix.map_single, map_one, spatialPlaneGenerator]

def realSpatialPlaneRotation (i : SpaceIndex) (t : ℝ) : Matrix SpaceIndex SpaceIndex ℝ :=
  NormedSpace.exp (t • realSpatialPlaneGenerator i)

def realSpinPlaneRotation (M : AlgebraData 2) (i : SpaceIndex) (t : ℝ) : GammaMatrix :=
  NormedSpace.exp (t • M.sourceSpinPlaneGenerator i 8)

theorem realSpatialPlaneRotation_orthogonal (i : SpaceIndex) (t : ℝ) :
    (realSpatialPlaneRotation i t).transpose * realSpatialPlaneRotation i t = 1 ∧
      realSpatialPlaneRotation i t * (realSpatialPlaneRotation i t).transpose = 1 := by
  apply exp_orthogonal_of_skew (t • realSpatialPlaneGenerator i)
  rw [Matrix.transpose_smul, realSpatialPlaneGenerator_skew, smul_neg]

theorem realSpinPlaneRotation_orthogonal (M : AlgebraData 2) (i : SpaceIndex) (t : ℝ) :
    (realSpinPlaneRotation M i t).transpose * realSpinPlaneRotation M i t = 1 ∧
      realSpinPlaneRotation M i t * (realSpinPlaneRotation M i t).transpose = 1 := by
  apply exp_orthogonal_of_skew (t • M.sourceSpinPlaneGenerator i 8)
  rw [Matrix.transpose_smul, M.sourceSpinPlaneGenerator_skew, smul_neg]

theorem realSpatialPlaneRotation_map (i : SpaceIndex) (t : ℝ) :
    (realSpatialPlaneRotation i t).map Complex.ofReal =
      NormedSpace.exp ((t : ℂ) • spatialPlaneGenerator i) := by
  rw [realSpatialPlaneRotation, complexify_exp, complexify_smul, realSpatialPlaneGenerator_map]

theorem realSpinPlaneRotation_map (M : AlgebraData 2) (i : SpaceIndex) (t : ℝ) :
    (realSpinPlaneRotation M i t).map Complex.ofReal =
      NormedSpace.exp (spinPlaneCoefficient M i t) := by
  rw [realSpinPlaneRotation, complexify_exp, complexify_smul, spinPlaneCoefficient]

#print axioms realSpatialPlaneRotation_orthogonal
#print axioms realSpinPlaneRotation_orthogonal
#print axioms realSpatialPlaneRotation_map
#print axioms realSpinPlaneRotation_map
end
end FCP.BFSSP3AuxHardyG18HBD7
