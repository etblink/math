import BMNR1Binding

/-! Exact unit-spinor normalization of the R-table. -/
set_option autoImplicit false
namespace FCP.BMNR1
open scoped BigOperators Matrix

theorem unitV_eq_smul (k : Fin 3) : unitV k = (1/2 : ℝ) • lift (v k) := by
  ext a
  change lift (v k) a / 2 = (1/2 : ℝ) * lift (v k) a
  ring

theorem realA_smul (i : Axis) (c : ℝ) (z : RealVec) :
    realA i (c • z) = c • realA i z := by
  exact Matrix.mulVec_smul (G i) c z

theorem realMass_smul (i : Axis) (c : ℝ) (z : RealVec) :
    realMass i (c • z) = c • realMass i z := by
  ext a
  simp only [realMass, realT, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem realDot_smul_both (c : ℝ) (z w : RealVec) :
    realDot (c • z) (c • w) = c^2 * realDot z w := by
  simp only [realDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem unit_rotation_table (k : Fin 3) (i j : Axis) :
    realR (unitV k) i j = (rExpected k i j : ℝ) / 4 := by
  rw [unitV_eq_smul, realR, realA_smul, realMass_smul, realDot_smul_both]
  have h := real_rotation_table k i j
  unfold realR at h
  rw [h]
  ring

/-- Actual upper-plane sums for the three real unit spinors. -/
theorem unit_rotation_sums (k : Fin 3) :
    realR (unitV k) 0 1 + realR (unitV k) 3 4 +
    realR (unitV k) 5 6 + realR (unitV k) 7 8 =
      ![-1,-5,3] k := by
  simp only [unit_rotation_table]
  fin_cases k <;> norm_num [rExpected, planeCoeff]

end FCP.BMNR1

#print axioms FCP.BMNR1.unitV_eq_smul
#print axioms FCP.BMNR1.realA_smul
#print axioms FCP.BMNR1.realMass_smul
#print axioms FCP.BMNR1.realDot_smul_both
#print axioms FCP.BMNR1.unit_rotation_table
#print axioms FCP.BMNR1.unit_rotation_sums
