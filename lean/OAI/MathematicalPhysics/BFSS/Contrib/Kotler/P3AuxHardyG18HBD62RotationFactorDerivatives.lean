import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD61SmoothColumnAllAngles
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD24PairedFermionGeneratorGaugeCommutation
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Differentiate the actual source star-plane factors at angle zero.
The chain/product rule for the moving smooth column is a separate gate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD62
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18G
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8
open scoped BigOperators Matrix.Norms.Operator

private theorem expCurve_hasDerivAt_zero {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (K : A) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • K)) K 0 := by
  simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
    (hasDerivAt_exp_smul_const K (0 : ℝ))

theorem spatialRotation_hasDerivAt_zero (i : SpaceIndex) :
    HasDerivAt (realSpatialPlaneRotation i) (realSpatialPlaneGenerator i) 0 :=
  expCurve_hasDerivAt_zero (realSpatialPlaneGenerator i)

#print axioms spatialRotation_hasDerivAt_zero

theorem spinRotation_hasDerivAt_zero (M : AlgebraData 2) (i : SpaceIndex) :
    HasDerivAt (realSpinPlaneRotation M i) (M.sourceSpinPlaneGenerator i 8) 0 :=
  expCurve_hasDerivAt_zero (M.sourceSpinPlaneGenerator i 8)

#print axioms spinRotation_hasDerivAt_zero

/-- Differentiate the actual row-convention orbital coordinate, not a column-action surrogate. -/
theorem orbitalCoordinate_hasDerivAt_zero (i : SpaceIndex) (X : Boson 2)
    (k : SpaceIndex) (C : ColorIndex 2) :
    HasDerivAt (fun t : ℝ => orbitalPlaneIsometry i t X (k, C))
      (∑ l : SpaceIndex, realSpatialPlaneGenerator i l k * X (l, C)) 0 := by
  let L : Matrix SpaceIndex SpaceIndex ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A => ∑ l : SpaceIndex, A l k * X (l, C)
      map_add' := by
        intro A B
        simp [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c A
        simp [Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
  let E := L.toContinuousLinearMap
  have h := E.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (spatialRotation_hasDerivAt_zero i)
  change HasDerivAt
    (fun t : ℝ => ∑ l : SpaceIndex, realSpatialPlaneRotation i t l k * X (l, C))
    (∑ l : SpaceIndex, realSpatialPlaneGenerator i l k * X (l, C)) 0 at h
  simpa only [orbitalPlaneIsometry_apply] using h

#print axioms orbitalCoordinate_hasDerivAt_zero

private theorem completeOp (H : Type*) [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] :
    CompleteSpace (H →L[ℂ] H) :=
  ContinuousLinearMap.instCompleteSpace

private theorem euclideanOp_complete (n : ℕ) :
    CompleteSpace (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := by
  let : CompleteSpace (EuclideanSpace ℂ (Fin n)) :=
    PiLp.completeSpace 2 (fun _ : Fin n => ℂ)
  exact completeOp (EuclideanSpace ℂ (Fin n))

attribute [local irreducible] planeK

/-- The actual bounded Fock unitary has the source generator as its real-angle derivative. -/
theorem planeUnitary_hasDerivAt_zero (M : AlgebraData 2) (i : SpaceIndex) :
    HasDerivAt (fun t : ℝ => (planeUnitary M i t : Op)) (planeK M i) 0 := by
  let : CompleteSpace Op := euclideanOp_complete (2 ^ (8 * colorDim 2))
  change HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • planeK M i))
    (planeK M i) 0
  have hc : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • planeK M i))
      (planeK M i) (0 : ℂ) := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      (hasDerivAt_exp_smul_const (planeK M i) (0 : ℂ))
  have hr : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) (0 : ℝ) := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using
      (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ)))
  simpa only [Function.comp_apply, one_smul] using
    (hc.scomp_of_eq (0 : ℝ) hr (by simp))

#print axioms planeUnitary_hasDerivAt_zero
end
end FCP.BFSSP3AuxHardyG18HBD62
