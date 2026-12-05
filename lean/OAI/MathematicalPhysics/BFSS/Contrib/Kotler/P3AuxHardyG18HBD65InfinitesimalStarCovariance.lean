import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD64MovingFockDerivative

/-! Differentiate the literal finite spin column and compare the actual two
derivatives of the qualified all-angle pointwise covariance. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD65
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18C FCP.BFSSP3AuxHardyG18G
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8
open FCP.BFSSP3AuxHardyG18HBD31
open FCP.BFSSP3AuxHardyG18HBD44 FCP.BFSSP3AuxHardyG18HBD45
open FCP.BFSSP3AuxHardyG18HBD46 FCP.BFSSP3AuxHardyG18HBD61
open FCP.BFSSP3AuxHardyG18HBD62 FCP.BFSSP3AuxHardyG18HBD63
open FCP.BFSSP3AuxHardyG18HBD64
open scoped BigOperators Matrix.Norms.Operator

private def spinColumnLinear (η : SpinIndex → SmoothCore 2)
    (a : SpinIndex) (X : Boson 2) : GammaMatrix →ₗ[ℝ] Fermion 2 where
  toFun A := ∑ b : SpinIndex, A b a • η b X
  map_add' A B := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c A := by
    change (∑ b : SpinIndex, (c • A) b a • η b X) =
      c • ∑ b : SpinIndex, A b a • η b X
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem spinColumn_hasDerivAt_zero (M : AlgebraData 2) (i : SpaceIndex)
    (η : SpinIndex → SmoothCore 2) (a : SpinIndex) (X : Boson 2) :
    HasDerivAt (fun t : ℝ => momentColumn (fun b Y => η b Y)
      (fun b => (↑(realSpinPlaneRotation M i t b a) : ℂ)) X)
      (momentColumn (fun b Y => η b Y)
        (fun b => (↑(M.sourceSpinPlaneGenerator i 8 b a) : ℂ)) X) 0 := by
  let L := (spinColumnLinear η a X).toContinuousLinearMap
  have h := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (spinRotation_hasDerivAt_zero M i)
  change HasDerivAt
    (fun t : ℝ => ∑ b : SpinIndex, realSpinPlaneRotation M i t b a • η b X)
    (∑ b : SpinIndex, M.sourceSpinPlaneGenerator i 8 b a • η b X) 0 at h
  simpa only [momentColumn, Complex.coe_smul] using h

#print axioms spinColumn_hasDerivAt_zero

attribute [local irreducible] planeK

theorem pairedInfinitesimalStarColumn (η : SpinIndex → SmoothCore 2)
    (hc : PairedSmoothColumnIntertwines η) (i : RotationIndex)
    (a : SpinIndex) (X : Boson 2) :
    planeK pairedAlgebraData i.val (η a X) +
      fderiv ℝ (η a : Boson 2 → Fermion 2) X (orbitalVelocity i.val X) =
      momentColumn (fun b Y => η b Y)
        (fun b => (↑(pairedAlgebraData.sourceSpinPlaneGenerator i.val 8 b a) : ℂ)) X := by
  have hl := movingPlaneFiber_hasDerivAt_zero pairedAlgebraData i.val (η a) X
  have hr := spinColumn_hasDerivAt_zero pairedAlgebraData i.val η a X
  have heq : (fun t : ℝ => planeFiber pairedAlgebraData i.val t
      (η a (orbitalPlaneIsometry i.val t X))) =
      (fun t : ℝ => momentColumn (fun b Y => η b Y)
        (fun b => (↑(realSpinPlaneRotation pairedAlgebraData i.val t b a) : ℂ)) X) := by
    funext t
    exact pairedPlaneColumn_pointwise η hc i t a X
  rw [heq] at hl
  exact hl.unique hr

#print axioms pairedInfinitesimalStarColumn
end
end FCP.BFSSP3AuxHardyG18HBD65
