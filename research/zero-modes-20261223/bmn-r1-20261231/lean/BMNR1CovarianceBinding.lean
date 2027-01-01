import BMNR1Binding
import BMNR1Covariance

/-! Bind the mass commutator to the actual real gamma matrices. -/
set_option autoImplicit false
namespace FCP.BMNR1
open scoped BigOperators Matrix

noncomputable def massMat (i : Axis) : Matrix Spin Spin ℝ :=
  (weight i : ℝ) • (G i * (G 0 * (G 1 * G 2)))

def planeMat (k : Fin 4) : Matrix Spin Spin ℝ :=
  G (leftAxis k) * G (rightAxis k)

theorem massMat_action (i : Axis) (z : RealVec) :
    massMat i *ᵥ z = realMass i z := by
  rw [massMat, Matrix.smul_mulVec]
  simp only [← Matrix.mulVec_mulVec]
  rfl

theorem planeMat_action (k : Fin 4) (z : Vec) :
    planeMat k *ᵥ lift z = lift (planeAct k z) := by
  simp only [planeMat, ← Matrix.mulVec_mulVec, gamma_act, planeAct]

theorem matrix_basis_entry (A : Matrix Spin Spin ℝ) (a b : Spin) :
    (A *ᵥ lift (basis b)) a = A a b := by
  change (∑ j : Spin, A a j * ((if j = b then 1 else 0 : ℤ) : ℝ)) = _
  rw [Finset.sum_eq_single b]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem real_mass_covariance (k : Fin 4) (i : Axis) :
    planeMat k * massMat i - massMat i * planeMat k =
      if i = rightAxis k then (2:ℝ) • massMat (leftAxis k)
      else if i = leftAxis k then (-2:ℝ) • massMat (rightAxis k)
      else 0 := by
  let A := planeMat k * massMat i - massMat i * planeMat k
  let B := if i = rightAxis k then (2:ℝ) • massMat (leftAxis k)
    else if i = leftAxis k then (-2:ℝ) • massMat (rightAxis k)
    else 0
  change A = B
  ext a b
  rw [← matrix_basis_entry A a b, ← matrix_basis_entry B a b]
  dsimp only [A, B]
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, massMat_action,
    realMass_eq, planeMat_action, Pi.sub_apply]
  have h := congrArg (fun x : ℤ => (x : ℝ)) (mass_covariance_entries k i a b)
  simp only [covLhs, covRhs, Int.cast_sub] at h
  by_cases h1 : i = rightAxis k
  · simp only [h1, ite_true, Matrix.smul_mulVec, massMat_action,
      realMass_eq, Pi.smul_apply, smul_eq_mul] at ⊢
    simp only [h1, ite_true, Int.cast_mul, Int.cast_ofNat] at h
    exact h
  · by_cases h2 : i = leftAxis k
    · rw [ite_eq_right h1, ite_eq_left h2]
      rw [ite_eq_right h1, ite_eq_left h2] at h
      simp only [Matrix.smul_mulVec, massMat_action, realMass_eq, Pi.smul_apply, smul_eq_mul]
      simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat] at h
      exact h
    · simp only [h1, h2, ite_false, Matrix.zero_mulVec, Pi.zero_apply] at ⊢
      simp only [h1, h2, ite_false, Int.cast_zero] at h
      exact h

end FCP.BMNR1

#print axioms FCP.BMNR1.massMat_action
#print axioms FCP.BMNR1.planeMat_action
#print axioms FCP.BMNR1.matrix_basis_entry
#print axioms FCP.BMNR1.real_mass_covariance
