import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD63MovingOrbitalDerivative

/-! G18HBD64: real-angle product rule for the literal moving Fock application.
Restrict the evaluation bilinear map, not the operator algebra. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD64
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD8
open FCP.BFSSP3AuxHardyG18HBD62 FCP.BFSSP3AuxHardyG18HBD63

theorem complexOperator_apply_hasDerivAt {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    {U : ℝ → H →L[ℂ] H} {u : ℝ → H} {K : H →L[ℂ] H} {w : H} {t : ℝ}
    (hU : HasDerivAt U K t) (hu : HasDerivAt u w t) :
    HasDerivAt (fun s : ℝ => U s (u s)) (K (u t) + U t w) t := by
  let B : (H →L[ℂ] H) →L[ℝ] H →L[ℝ] H :=
    ((ContinuousLinearMap.apply ℂ H :
      H →L[ℂ] (H →L[ℂ] H) →L[ℂ] H).flip).bilinearRestrictScalars ℝ
  have h := B.hasDerivAt_of_bilinear (fun _ => hU) (fun _ => hu)
  change HasDerivAt (fun s : ℝ => U s (u s)) (U t w + K (u t)) t at h
  rw [add_comm] at h
  exact h

#print axioms complexOperator_apply_hasDerivAt

private theorem complexExp_zeroAngle {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] (K : A) :
    NormedSpace.exp ((0 : ℂ) • K) = 1 := by
  rw [zero_smul, NormedSpace.exp_zero]

attribute [local irreducible] planeK

set_option backward.isDefEq.respectTransparency false in
theorem planeFiber_zero_apply (M : AlgebraData 2) (i : SpaceIndex) (v : Fermion 2) :
    planeFiber M i 0 v = v := by
  rw [planeFiber_apply, Complex.ofReal_zero]
  have h : NormedSpace.exp ((0 : ℂ) • planeK M i) = (1 : Op) :=
    complexExp_zeroAngle (planeK M i)
  exact congrArg (fun T : Op => T v) h

#print axioms planeFiber_zero_apply

set_option backward.isDefEq.respectTransparency false in
theorem movingPlaneFiber_hasDerivAt_zero (M : AlgebraData 2) (i : SpaceIndex)
    (f : SmoothCore 2) (X : Boson 2) :
    HasDerivAt (fun t : ℝ => planeFiber M i t (f (orbitalPlaneIsometry i t X)))
      (planeK M i (f X) +
        fderiv ℝ (f : Boson 2 → Fermion 2) X (orbitalVelocity i X)) 0 := by
  let U : ℝ → Op := fun t => (planeUnitary M i t : Op)
  let u : ℝ → Fermion 2 := fun t => f (orbitalPlaneIsometry i t X)
  let w : Fermion 2 := fderiv ℝ (f : Boson 2 → Fermion 2) X (orbitalVelocity i X)
  have hU : HasDerivAt U (planeK M i) 0 := planeUnitary_hasDerivAt_zero M i
  have hu : HasDerivAt u w 0 := movingSmoothColumn_hasDerivAt_zero f i X
  have h := complexOperator_apply_hasDerivAt hU hu
  have hfun : (fun t : ℝ => U t (u t)) =
      (fun t : ℝ => planeFiber M i t (f (orbitalPlaneIsometry i t X))) := by
    funext t
    exact (planeFiber_apply M i t (u t)).symm
  have hu0 : u 0 = f X := congrArg (fun Y : Boson 2 => f Y) (orbitalCurve_zero i X)
  have hUw : U 0 w = w := by
    change planeFiber M i 0 w = w
    exact planeFiber_zero_apply M i w
  rw [hfun, hu0, hUw] at h
  exact h

#print axioms movingPlaneFiber_hasDerivAt_zero
end
end FCP.BFSSP3AuxHardyG18HBD64
