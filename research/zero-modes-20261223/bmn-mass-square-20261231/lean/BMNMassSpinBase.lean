import BMNR1Unit

/-! Unit-normalized mass coefficients and full ordered cubic tensor.
The zero diagonal of gammaTwo is explicit, not the diagonal of an
ordered Clifford product. -/
set_option autoImplicit false
namespace FCP.BMNR1
open scoped BigOperators Matrix

def bracketTwo (i j : Axis) (z : Vec) : Vec :=
  if i = j then 0 else bracket i j z

def eps012 (i j k : Axis) : ℤ :=
  if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) then 1
  else if (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) then -1
  else 0

theorem unit_mass_gram (k : Fin 3) (i j : Axis) :
    realDot (realMass i (unitV k)) (realMass j (unitV k)) =
      if i = j then (weight i : ℝ)^2 else 0 := by
  rw [unitV_eq_smul, realMass_smul, realMass_smul, realDot_smul_both, real_mass_gram]
  split_ifs <;> push_cast <;> ring

theorem realBracket_smul (i j : Axis) (c : ℝ) (z : RealVec) :
    realBracket i j (c • z) = c • realBracket i j z := by
  ext a
  simp only [realBracket, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

def realBracketTwo (i j : Axis) (z : RealVec) : RealVec :=
  if i = j then 0 else realBracket i j z

theorem realBracketTwo_smul (i j : Axis) (c : ℝ) (z : RealVec) :
    realBracketTwo i j (c • z) = c • realBracketTwo i j z := by
  unfold realBracketTwo
  split_ifs
  · simp
  · exact realBracket_smul i j c z

theorem realBracketTwo_eq (i j : Axis) (z : Vec) :
    realBracketTwo i j (lift z) = lift (bracketTwo i j z) := by
  unfold realBracketTwo bracketTwo
  split_ifs
  · ext a
    simp [lift]
  · exact realBracket_eq i j z

theorem realSkewKM_smul (c : ℝ) (z : RealVec) (p q : Spin) :
    realSkewKM (c • z) p q = c^2 * realSkewKM z p q := by
  simp only [realSkewKM, realA_smul, realMass_smul, Pi.smul_apply, smul_eq_mul]
  have h (i : Axis) : c * realA i z p * (c * realMass i z q) -
      c * realA i z q * (c * realMass i z p) =
    c^2 * (realA i z p * realMass i z q - realA i z q * realMass i z p) := by ring
  simp_rw [h, ← Finset.mul_sum]
  ring

theorem unit_skew_contraction (k : Fin 3) (p q : Spin) :
    realSkewKM (unitV k) p q =
      -3 * realT (lift (basis q)) p -
      (((planeCoeff k 0 1 : ℝ) / 4) * (G 0 *ᵥ (G 1 *ᵥ lift (basis q))) p +
       ((planeCoeff k 3 4 : ℝ) / 4) * (G 3 *ᵥ (G 4 *ᵥ lift (basis q))) p +
       ((planeCoeff k 5 6 : ℝ) / 4) * (G 5 *ᵥ (G 6 *ᵥ lift (basis q))) p +
       ((planeCoeff k 7 8 : ℝ) / 4) * (G 7 *ᵥ (G 8 *ᵥ lift (basis q))) p) := by
  rw [unitV_eq_smul, realSkewKM_smul, real_skew_contraction]
  ring

theorem unit_rotation_diag (k : Fin 3) (i : Axis) : realR (unitV k) i i = 0 := by
  rw [unit_rotation_table]
  simp [rExpected]

theorem unit_trace (k : Fin 3) :
    ∑ p : Spin, ∑ i : Axis, realA i (unitV k) p * realMass i (unitV k) p = 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => unit_rotation_diag k i

end FCP.BMNR1

#print axioms FCP.BMNR1.unit_mass_gram
#print axioms FCP.BMNR1.realBracket_smul
#print axioms FCP.BMNR1.realBracketTwo_smul
#print axioms FCP.BMNR1.realBracketTwo_eq
#print axioms FCP.BMNR1.realSkewKM_smul
#print axioms FCP.BMNR1.unit_skew_contraction
#print axioms FCP.BMNR1.unit_rotation_diag
#print axioms FCP.BMNR1.unit_trace
