import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD62RotationFactorDerivatives

/-! Independently instantiate the literal paired source and audit the (0,8) row signs. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD62Independent
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18G
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8
open FCP.BFSSP3AuxHardyG18HBD24 FCP.BFSSP3AuxHardyG18HBD62
open FCP.BFSSBIL0COriginalFockQuadraticGaugeInvariant
open scoped BigOperators Matrix.Norms.Operator

private theorem single_column_sum (r c k : SpaceIndex) (X : Boson 2) (C : ColorIndex 2) :
    (∑ l : SpaceIndex, Matrix.single r c (1 : ℝ) l k * X (l, C)) =
      if c = k then X (r, C) else 0 := by
  by_cases h : c = k
  · subst k
    simp [Matrix.single_apply, ite_mul, Finset.sum_ite_eq]
  · simp [h]

theorem original_orbital_zero_left_derivative (X : Boson 2) (C : ColorIndex 2) :
    HasDerivAt (fun t : ℝ => orbitalPlaneIsometry 0 t X (0, C)) (- X (8, C)) 0 := by
  have h := orbitalCoordinate_hasDerivAt_zero 0 X 0 C
  simpa only [realSpatialPlaneGenerator, Matrix.sub_apply, sub_mul,
    Finset.sum_sub_distrib, single_column_sum, show (8 : SpaceIndex) ≠ 0 by decide,
    ite_false, ite_true, zero_sub] using h

#print axioms original_orbital_zero_left_derivative

theorem original_orbital_zero_right_derivative (X : Boson 2) (C : ColorIndex 2) :
    HasDerivAt (fun t : ℝ => orbitalPlaneIsometry 0 t X (8, C)) (X (0, C)) 0 := by
  have h := orbitalCoordinate_hasDerivAt_zero 0 X 8 C
  simpa only [realSpatialPlaneGenerator, Matrix.sub_apply, sub_mul,
    Finset.sum_sub_distrib, single_column_sum, show (0 : SpaceIndex) ≠ 8 by decide,
    ite_false, ite_true, sub_zero] using h

#print axioms original_orbital_zero_right_derivative

theorem original_spin_zero_derivative :
    HasDerivAt (realSpinPlaneRotation pairedAlgebraData 0)
      ((1 / 2 : ℝ) • (pairedAlgebraData.gamma 0 * pairedAlgebraData.gamma 8)) 0 := by
  simpa only [sourceSpinPlaneGenerator,
    pairedAlgebraData.sourceGammaTwo_eq_mul 0 8 (by decide : (0 : SpaceIndex) ≠ 8)] using
    (spinRotation_hasDerivAt_zero pairedAlgebraData 0)

#print axioms original_spin_zero_derivative

theorem original_fock_zero_derivative :
    HasDerivAt (fun t : ℝ => (planeUnitary pairedAlgebraData 0 t : Op))
      (originalColorQuadratic
        (Matrix.of fun a b => pairedAlgebraData.sourceSpinPlaneGenerator 0 8 a b / 2)) 0 := by
  rw [← pairedPlaneK_eq_colorQuadratic]
  exact planeUnitary_hasDerivAt_zero pairedAlgebraData 0

#print axioms original_fock_zero_derivative
end
end FCP.BFSSP3AuxHardyG18HBD62Independent
