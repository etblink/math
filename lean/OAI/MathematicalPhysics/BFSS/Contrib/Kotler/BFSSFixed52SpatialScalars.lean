import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52GaussianProfile
import Batteries.Tactic.OpenPrivate

/-! Spatial invariance of the literal trial's scalar factors and its effect on row assembly. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
noncomputable section
open OAI.BFSSQuantum
open scoped BigOperators Matrix

open private gram in invariantU
open private projectionSq in profileQuadratic

/-- Right multiplication in the original color-by-space convention. -/
def SpatialCoordinates (A : Matrix SpaceIndex SpaceIndex ℝ)
    (x y : TrialCoordinates) : Prop :=
  ∀ k c, y k c = ∑ l : SpaceIndex, A l k * x l c

private theorem dotProduct_right_rotation (A : Matrix SpaceIndex SpaceIndex ℝ)
    (hA : A * A.transpose = 1) (u v : SpaceIndex → ℝ) :
    (u ᵥ* A) ⬝ᵥ (v ᵥ* A) = u ⬝ᵥ v := by
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_vecMul, hA, Matrix.one_mulVec]

private theorem gram_right_rotation {A : Matrix SpaceIndex SpaceIndex ℝ}
    {x y : TrialCoordinates} (hA : A * A.transpose = 1) (h : SpatialCoordinates A x y)
    (a b : TrialColor) :
    gram y a b = gram x a b := by
  have col (c : TrialColor) : (fun k => y k c) = (fun k => x k c) ᵥ* A := by
    funext k
    simpa only [Matrix.vecMul, dotProduct, mul_comm] using h k c
  change (fun k => y k a) ⬝ᵥ (fun k => y k b) = (fun k => x k a) ⬝ᵥ (fun k => x k b)
  rw [col a, col b, dotProduct_right_rotation A hA]

/-- The two invariant polynomial multipliers depend only on the spatial Gram entries. -/
theorem spatial_invariants {A : Matrix SpaceIndex SpaceIndex ℝ}
    {x y : TrialCoordinates} (hA : A * A.transpose = 1) (h : SpatialCoordinates A x y) :
    invariantS y = invariantS x ∧ invariantU y = invariantU x := by
  have hg := gram_right_rotation hA h
  constructor
  · calc
      invariantS y = ∑ a : TrialColor, gram y a a := by
        unfold invariantS gram
        simp only [pow_two]
        exact Finset.sum_comm
      _ = ∑ a : TrialColor, gram x a a := Finset.sum_congr rfl (fun a _ => hg a a)
      _ = invariantS x := by
        unfold invariantS gram
        simp only [pow_two]
        exact Finset.sum_comm
  · simp only [invariantU, hg]

private theorem projected_right_rotation {A : Matrix SpaceIndex SpaceIndex ℝ}
    {x y : TrialCoordinates} (h : SpatialCoordinates A x y) (n : ProfileSphere) :
    (fun k => ∑ a : TrialColor, (n : ProfileAxis) a * y k a) =
      (fun k => ∑ a : TrialColor, (n : ProfileAxis) a * x k a) ᵥ* A := by
  funext k
  change ∀ k c, y k c = ∑ l : SpaceIndex, A l k * x l c at h
  simp only [h, Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The unaveraged quadratic is spatially invariant for each profile direction. -/
theorem spatial_profileQuadratic {A : Matrix SpaceIndex SpaceIndex ℝ}
    {x y : TrialCoordinates} (hA : A * A.transpose = 1) (h : SpatialCoordinates A x y)
    (w : ℚ × ℚ) (n : ProfileSphere) :
    profileQuadratic w n y = profileQuadratic w n x := by
  have hs := (spatial_invariants hA h).1
  have hp : projectionSq n y = projectionSq n x := by
    simp only [projectionSq, pow_two]
    change (fun k => ∑ a : TrialColor, (n : ProfileAxis) a * y k a) ⬝ᵥ
        (fun k => ∑ a : TrialColor, (n : ProfileAxis) a * y k a) =
      (fun k => ∑ a : TrialColor, (n : ProfileAxis) a * x k a) ⬝ᵥ
        (fun k => ∑ a : TrialColor, (n : ProfileAxis) a * x k a)
    rw [projected_right_rotation h n, dotProduct_right_rotation A hA]
  rw [profileQuadratic, profileQuadratic, hs, hp]

theorem spatial_gaussianProfile {A : Matrix SpaceIndex SpaceIndex ℝ}
    {X Y : Boson 2} (hA : A * A.transpose = 1)
    (h : SpatialCoordinates A (trialCoordinates X) (trialCoordinates Y)) (w : ℚ × ℚ) :
    gaussianProfile w Y = gaussianProfile w X := by
  unfold gaussianProfile
  apply MeasureTheory.integral_congr_ae
  filter_upwards with n
  rw [spatial_profileQuadratic hA h]

/-- Pointwise covariance of the literal family cores implies covariance of the assembled trial. -/
theorem originalGaussianTrial_spatial_transport (M : AlgebraData 2) (v : Fermion 2)
    (T : Fermion 2 →ₗ[ℝ] Fermion 2) {A : Matrix SpaceIndex SpaceIndex ℝ} {X Y : Boson 2}
    (hA : A * A.transpose = 1) (h : SpatialCoordinates A (trialCoordinates X) (trialCoordinates Y))
    (hcore : ∀ r ∈ rows,
      T (originalTrialCore M v r.family r.power Y) = originalTrialCore M v r.family r.power X) :
    T (originalGaussianTrial M v Y) = originalGaussianTrial M v X := by
  have hs := spatial_invariants hA h
  unfold originalGaussianTrial trial
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro r hr
  simp only [Function.comp_apply, rowPolynomial, map_smul,
    hs.1, hs.2, spatial_gaussianProfile hA h, hcore r hr]

#print axioms spatial_invariants
#print axioms spatial_profileQuadratic
#print axioms spatial_gaussianProfile
#print axioms originalGaussianTrial_spatial_transport

end
end FCP.BFSSFixed52
