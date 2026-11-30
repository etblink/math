import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD7RealPlaneRotations
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Lp.Matrix

/-! The original row-convention spatial rotation on the Boson 2 carrier. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD8
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18HBD7
open scoped BigOperators

/-- Use the matrix and its transpose as inverse maps on the native Euclidean carrier. -/
private def orthogonalMatrixIsometry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hleft : A.transpose * A = 1) (hright : A * A.transpose = 1) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι := by
  let L := A.toEuclideanLin
  let T := A.transpose.toEuclideanLin
  have hLT : L.comp T = LinearMap.id := by
    change A.toEuclideanLin.comp A.transpose.toEuclideanLin = LinearMap.id
    rw [← Matrix.toLpLin_mul_same 2, hright, Matrix.toLpLin_one]
  have hTL : T.comp L = LinearMap.id := by
    change A.transpose.toEuclideanLin.comp A.toEuclideanLin = LinearMap.id
    rw [← Matrix.toLpLin_mul_same 2, hleft, Matrix.toLpLin_one]
  have hAdj : T = L.adjoint := by
    change A.transpose.toEuclideanLin = A.toEuclideanLin.adjoint
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]
    exact Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  refine ⟨LinearEquiv.ofLinearMap L T hLT hTL, ?_⟩
  intro x
  change ‖L x‖ = ‖x‖
  have hx : T (L x) = x :=
    congrArg (fun f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι => f x) hTL
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖L x‖ ^ 2 = inner ℝ (L x) (L x) := (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ x (L.adjoint (L x)) := (L.adjoint_inner_right x (L x)).symm
    _ = ‖x‖ ^ 2 := by rw [← hAdj, hx, real_inner_self_eq_norm_sq]

private abbrev BosonLabel := SpaceIndex × ColorIndex 2

private def bosonColorBlock (A : Matrix SpaceIndex SpaceIndex ℝ) :
    Matrix BosonLabel BosonLabel ℝ :=
  Matrix.blockDiagonal (fun _ : ColorIndex 2 => A)

private theorem bosonColorBlock_transpose (A : Matrix SpaceIndex SpaceIndex ℝ) :
    (bosonColorBlock A).transpose = bosonColorBlock A.transpose :=
  Matrix.blockDiagonal_transpose (fun _ : ColorIndex 2 => A)

private theorem bosonColorBlock_mul (A B : Matrix SpaceIndex SpaceIndex ℝ) :
    bosonColorBlock (A * B) = bosonColorBlock A * bosonColorBlock B :=
  Matrix.blockDiagonal_mul (fun _ : ColorIndex 2 => A) (fun _ : ColorIndex 2 => B)

private theorem bosonColorBlock_one : bosonColorBlock 1 = 1 :=
  Matrix.blockDiagonal_one

private theorem bosonColorBlock_apply (A : Matrix SpaceIndex SpaceIndex ℝ) (X : Boson 2)
    (k : SpaceIndex) (C : ColorIndex 2) :
    (bosonColorBlock A).toEuclideanLin X (k, C) =
      ∑ l : SpaceIndex, A k l * X (l, C) := by
  change (∑ p : BosonLabel, bosonColorBlock A (k, C) p * X p) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  simp only [bosonColorBlock, Matrix.blockDiagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- In the color-by-space row convention this is right multiplication by the spatial factor. -/
def orbitalPlaneIsometry (i : SpaceIndex) (t : ℝ) : Boson 2 ≃ₗᵢ[ℝ] Boson 2 := by
  let O := realSpatialPlaneRotation i t
  have h : O.transpose * O = 1 ∧ O * O.transpose = 1 :=
    realSpatialPlaneRotation_orthogonal i t
  exact orthogonalMatrixIsometry (bosonColorBlock O.transpose)
    (by rw [bosonColorBlock_transpose, Matrix.transpose_transpose,
      ← bosonColorBlock_mul, h.2, bosonColorBlock_one])
    (by rw [bosonColorBlock_transpose, Matrix.transpose_transpose,
      ← bosonColorBlock_mul, h.1, bosonColorBlock_one])

theorem orbitalPlaneIsometry_apply (i : SpaceIndex) (t : ℝ) (X : Boson 2)
    (k : SpaceIndex) (C : ColorIndex 2) :
    orbitalPlaneIsometry i t X (k, C) =
      ∑ l : SpaceIndex, realSpatialPlaneRotation i t l k * X (l, C) :=
  bosonColorBlock_apply (realSpatialPlaneRotation i t).transpose X k C

theorem orbitalPlaneIsometry_symm_apply (i : SpaceIndex) (t : ℝ) (X : Boson 2)
    (k : SpaceIndex) (C : ColorIndex 2) :
    (orbitalPlaneIsometry i t).symm X (k, C) =
      ∑ l : SpaceIndex, realSpatialPlaneRotation i t k l * X (l, C) := by
  change (bosonColorBlock (realSpatialPlaneRotation i t).transpose).transpose.toEuclideanLin
    X (k, C) = _
  rw [bosonColorBlock_transpose, Matrix.transpose_transpose]
  exact bosonColorBlock_apply (realSpatialPlaneRotation i t) X k C

#print axioms orbitalPlaneIsometry_apply
#print axioms orbitalPlaneIsometry_symm_apply
end
end FCP.BFSSP3AuxHardyG18HBD8
