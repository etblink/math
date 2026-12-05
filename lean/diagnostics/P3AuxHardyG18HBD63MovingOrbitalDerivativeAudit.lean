import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD63MovingOrbitalDerivative

/-! Independent source-coordinate sign checks and actual smooth-column chain consumer. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD63Independent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8
open FCP.BFSSP3AuxHardyG18HBD63
open scoped BigOperators Matrix.Norms.Operator

private theorem single_column_sum (r c k : SpaceIndex) (X : Boson 2) (C : ColorIndex 2) :
    (∑ l : SpaceIndex, Matrix.single r c (1 : ℝ) l k * X (l, C)) =
      if c = k then X (r, C) else 0 := by
  by_cases h : c = k
  · subst k
    simp [Matrix.single_apply, ite_mul, Finset.sum_ite_eq]
  · simp [h]

theorem original_velocity_zero_left (X : Boson 2) (C : ColorIndex 2) :
    orbitalVelocity 0 X (0, C) = - X (8, C) := by
  rw [orbitalVelocity_apply]
  simp only [realSpatialPlaneGenerator, Matrix.sub_apply, sub_mul,
    Finset.sum_sub_distrib, single_column_sum, show (8 : SpaceIndex) ≠ 0 by decide,
    ite_false, ite_true, zero_sub]

#print axioms original_velocity_zero_left

theorem original_velocity_zero_right (X : Boson 2) (C : ColorIndex 2) :
    orbitalVelocity 0 X (8, C) = X (0, C) := by
  rw [orbitalVelocity_apply]
  simp only [realSpatialPlaneGenerator, Matrix.sub_apply, sub_mul,
    Finset.sum_sub_distrib, single_column_sum, show (0 : SpaceIndex) ≠ 8 by decide,
    ite_false, ite_true, sub_zero]

#print axioms original_velocity_zero_right

theorem original_moving_column_zero_derivative (η : SpinIndex → SmoothCore 2)
    (a : SpinIndex) (X : Boson 2) :
    HasDerivAt (fun t : ℝ => η a (orbitalPlaneIsometry 0 t X))
      (fderiv ℝ (η a : Boson 2 → Fermion 2) X
        (WithLp.toLp 2 (fun p : SpaceIndex × ColorIndex 2 =>
          ∑ l : SpaceIndex, realSpatialPlaneGenerator 0 l p.1 * X (l, p.2)))) 0 := by
  have hv : orbitalVelocity 0 X =
      WithLp.toLp 2 (fun p : SpaceIndex × ColorIndex 2 =>
        ∑ l : SpaceIndex, realSpatialPlaneGenerator 0 l p.1 * X (l, p.2)) := by
    apply PiLp.ext
    intro q
    exact orbitalVelocity_apply 0 X q.1 q.2
  rw [← hv]
  exact movingSmoothColumn_hasDerivAt_zero (η a) 0 X

#print axioms original_moving_column_zero_derivative
end
end FCP.BFSSP3AuxHardyG18HBD63Independent
