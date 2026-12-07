import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52SpatialScalars
import Batteries.Tactic.OpenPrivate

/-! Separate the literal ordered cubic tensor's spatial trace from the Fock contraction. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
noncomputable section
open OAI.BFSSQuantum
open scoped BigOperators Matrix

open private gram in invariantU
open private colorSymmetricCube traceInsertion swapTensor in orderedH3Tensor
open private delta in traceInsertion

private theorem h3_dotProduct_right_rotation (A : Matrix SpaceIndex SpaceIndex ℝ)
    (hA : A * A.transpose = 1) (u v : SpaceIndex → ℝ) :
    (u ᵥ* A) ⬝ᵥ (v ᵥ* A) = u ⬝ᵥ v := by
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_vecMul, hA, Matrix.one_mulVec]

private theorem h3_gram_right_rotation {A : Matrix SpaceIndex SpaceIndex ℝ}
    {x y : TrialCoordinates} (hA : A * A.transpose = 1) (h : SpatialCoordinates A x y)
    (a b : TrialColor) :
    gram y a b = gram x a b := by
  have col (c : TrialColor) : (fun k => y k c) = (fun k => x k c) ᵥ* A := by
    funext k
    simpa only [Matrix.vecMul, dotProduct, mul_comm] using h k c
  change (fun k => y k a) ⬝ᵥ (fun k => y k b) = (fun k => x k a) ⬝ᵥ (fun k => x k b)
  rw [col a, col b, h3_dotProduct_right_rotation A hA]

private def spatialMix (O : Matrix SpaceIndex SpaceIndex ℝ) :
    (SpaceIndex → ℝ) →ₗ[ℝ] (SpaceIndex → ℝ) where
  toFun v k := ∑ l : SpaceIndex, O l k * v l
  map_add' v w := by
    funext k
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring

private def cubeTrace (x : TrialCoordinates) (a b c : TrialColor) : SpaceIndex → ℝ :=
  fun k => ∑ i : SpaceIndex, colorSymmetricCube x a b c (i, i, k)

private theorem cubeTrace_eq (x : TrialCoordinates) (a b c : TrialColor) :
    cubeTrace x a b c =
      (2 : ℝ) • (gram x a b • (fun k => x k c) +
        gram x a c • (fun k => x k b) + gram x b c • (fun k => x k a)) := by
  funext k
  change (∑ i : SpaceIndex, colorSymmetricCube x a b c (i, i, k)) =
    2 * (gram x a b * x k c + gram x a c * x k b + gram x b c * x k a)
  calc
    _ = ∑ i : SpaceIndex, 2 * (x i a * x i b * x k c +
        x i a * x i c * x k b + x i b * x i c * x k a) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [colorSymmetricCube]
      ring
    _ = _ := by
      rw [← Finset.mul_sum]
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, gram]

private theorem cubeTrace_transport {O : Matrix SpaceIndex SpaceIndex ℝ}
    {x y : TrialCoordinates} (hO : O * O.transpose = 1) (hxy : SpatialCoordinates O x y)
    (a b c : TrialColor) :
    cubeTrace y a b c = spatialMix O (cubeTrace x a b c) := by
  have hg := h3_gram_right_rotation hO hxy
  have hc (d : TrialColor) : (fun k => y k d) = spatialMix O (fun k => x k d) := by
    funext k
    exact hxy k d
  rw [cubeTrace_eq, cubeTrace_eq]
  simp only [map_smul, map_add, hg, hc]

/-- The spatial trace of the literal color-trace-subtracted cube. -/
def h3ProjectedTrace (x : TrialCoordinates) (a b c : TrialColor) : SpaceIndex → ℝ :=
  fun k => ∑ i : SpaceIndex,
    ((5 : ℝ) • colorSymmetricCube x - traceInsertion (colorSymmetricCube x)) a b c (i, i, k)

private theorem doubleTrace_sum (x : TrialCoordinates) (c : TrialColor) (k : SpaceIndex) :
    (∑ i : SpaceIndex, ∑ d : TrialColor, colorSymmetricCube x d d c (i, i, k)) =
      ∑ d : TrialColor, cubeTrace x d d c k := by
  unfold cubeTrace
  exact Finset.sum_comm

private theorem h3ProjectedTrace_eq (x : TrialCoordinates) (a b c : TrialColor) :
    h3ProjectedTrace x a b c = (5 : ℝ) • cubeTrace x a b c -
      (delta a b • (∑ d : TrialColor, cubeTrace x d d c) +
        delta a c • (∑ d : TrialColor, cubeTrace x d d b) +
        delta b c • (∑ d : TrialColor, cubeTrace x d d a)) := by
  funext k
  simp only [h3ProjectedTrace, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    Finset.sum_apply, smul_eq_mul]
  simp only [traceInsertion, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, doubleTrace_sum, cubeTrace]

private theorem h3ProjectedTrace_mix {O : Matrix SpaceIndex SpaceIndex ℝ}
    {x y : TrialCoordinates} (hO : O * O.transpose = 1) (hxy : SpatialCoordinates O x y)
    (a b c : TrialColor) :
    h3ProjectedTrace y a b c = spatialMix O (h3ProjectedTrace x a b c) := by
  rw [h3ProjectedTrace_eq, h3ProjectedTrace_eq]
  simp only [map_sub, map_add, map_smul, map_sum, cubeTrace_transport hO hxy]

/-- Orthogonal spatial transport of the one remaining free spatial index. -/
theorem h3ProjectedTrace_spatial_transport {O : Matrix SpaceIndex SpaceIndex ℝ}
    {x y : TrialCoordinates} (hO : O * O.transpose = 1) (hxy : SpatialCoordinates O x y)
    (a b c : TrialColor) (k : SpaceIndex) :
    h3ProjectedTrace y a b c k =
      ∑ l : SpaceIndex, O l k * h3ProjectedTrace x a b c l :=
  congrFun (h3ProjectedTrace_mix hO hxy a b c) k

/-- The literal H3 tensor inserts the spatial trace in precisely three ordered slots. -/
theorem orderedH3Tensor_trace_formula (x : TrialCoordinates) (a b c : TrialColor)
    (i j k : SpaceIndex) :
    orderedH3Tensor x a b c (i, j, k) =
      (if i = j then 1 else 0) * h3ProjectedTrace x a b c k +
      (if i = k then 1 else 0) * h3ProjectedTrace x a b c j +
      (if j = k then 1 else 0) * h3ProjectedTrace x a b c i := rfl

#print axioms h3ProjectedTrace_spatial_transport
#print axioms orderedH3Tensor_trace_formula

end
end FCP.BFSSFixed52
