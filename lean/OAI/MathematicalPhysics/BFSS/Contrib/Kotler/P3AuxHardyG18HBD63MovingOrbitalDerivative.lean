import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD62RotationFactorDerivatives

/-! G18HBD63: the original moving bosonic argument and its smooth-column chain rule.
The Fock evaluation product rule is deliberately separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD63
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8
open FCP.BFSSP3AuxHardyG18HBD62
open scoped BigOperators Matrix.Norms.Operator

private def orbitalMatrixValue (A : Matrix SpaceIndex SpaceIndex ℝ)
    (X : Boson 2) : Boson 2 :=
  WithLp.toLp 2 (fun p : SpaceIndex × ColorIndex 2 =>
    ∑ l : SpaceIndex, A l p.1 * X (l, p.2))

def orbitalVelocity (i : SpaceIndex) (X : Boson 2) : Boson 2 :=
  orbitalMatrixValue (realSpatialPlaneGenerator i) X

theorem orbitalVelocity_apply (i : SpaceIndex) (X : Boson 2)
    (k : SpaceIndex) (C : ColorIndex 2) :
    orbitalVelocity i X (k, C) =
      ∑ l : SpaceIndex, realSpatialPlaneGenerator i l k * X (l, C) := rfl

#print axioms orbitalVelocity_apply

private def orbitalMatrixLinear (X : Boson 2) :
    Matrix SpaceIndex SpaceIndex ℝ →ₗ[ℝ] Boson 2 where
  toFun A := orbitalMatrixValue A X
  map_add' A B := by
    apply PiLp.ext
    intro q
    change (∑ l : SpaceIndex, (A + B) l q.1 * X (l, q.2)) =
      (∑ l : SpaceIndex, A l q.1 * X (l, q.2)) +
        ∑ l : SpaceIndex, B l q.1 * X (l, q.2)
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    apply PiLp.ext
    intro q
    change (∑ l : SpaceIndex, (c • A) l q.1 * X (l, q.2)) =
      c * ∑ l : SpaceIndex, A l q.1 * X (l, q.2)
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem orbitalCurve_hasDerivAt_zero (i : SpaceIndex) (X : Boson 2) :
    HasDerivAt (fun t : ℝ => orbitalPlaneIsometry i t X) (orbitalVelocity i X) 0 := by
  let L := (orbitalMatrixLinear X).toContinuousLinearMap
  have h := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (spatialRotation_hasDerivAt_zero i)
  have hfun : (fun t : ℝ => L (realSpatialPlaneRotation i t)) =
      (fun t : ℝ => orbitalPlaneIsometry i t X) := by
    funext t
    apply PiLp.ext
    intro q
    change (∑ l : SpaceIndex, realSpatialPlaneRotation i t l q.1 * X (l, q.2)) =
      orbitalPlaneIsometry i t X (q.1, q.2)
    exact (orbitalPlaneIsometry_apply i t X q.1 q.2).symm
  change HasDerivAt (fun t : ℝ => L (realSpatialPlaneRotation i t))
    (orbitalVelocity i X) 0 at h
  rw [hfun] at h
  exact h

#print axioms orbitalCurve_hasDerivAt_zero

theorem orbitalCurve_zero (i : SpaceIndex) (X : Boson 2) :
    orbitalPlaneIsometry i 0 X = X := by
  apply PiLp.ext
  intro q
  rw [orbitalPlaneIsometry_apply i 0 X q.1 q.2, realSpatialPlaneRotation,
    zero_smul, NormedSpace.exp_zero]
  simp [Matrix.one_apply]

#print axioms orbitalCurve_zero

theorem movingSmoothColumn_hasDerivAt_zero (f : SmoothCore 2)
    (i : SpaceIndex) (X : Boson 2) :
    HasDerivAt (fun t : ℝ => f (orbitalPlaneIsometry i t X))
      (fderiv ℝ (f : Boson 2 → Fermion 2) X (orbitalVelocity i X)) 0 := by
  have hf : HasFDerivAt (f : Boson 2 → Fermion 2)
      (fderiv ℝ (f : Boson 2 → Fermion 2) X) X :=
    (f.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
  exact hf.comp_hasDerivAt_of_eq 0 (orbitalCurve_hasDerivAt_zero i X)
    (orbitalCurve_zero i X).symm

#print axioms movingSmoothColumn_hasDerivAt_zero
end
end FCP.BFSSP3AuxHardyG18HBD63
