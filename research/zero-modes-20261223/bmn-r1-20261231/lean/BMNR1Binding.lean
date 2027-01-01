import BMNR1Spin
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.SU2RealGammaProbe

/-! Real-matrix binding of the integer certificates to the actual upstream
FCP.BFSSGamma9.gamma. No fermion representation or charge-domain claim. -/
set_option autoImplicit false
namespace FCP.BMNR1
open scoped BigOperators Matrix

abbrev RealVec := Spin → ℝ

def lift (z : Vec) : RealVec := fun a => (z a : ℝ)

abbrev G := FCP.BFSSGamma9.gamma

/-- This is a definitional equality to the actual imported gamma source,
not just agreement of two computed tables at a test sample. -/
theorem gamma_entry (i : Axis) (a b : Spin) :
    G i a b = ((if perm i a = b then sign i a else 0 : ℤ) : ℝ) := by
  rfl

theorem gamma_act (i : Axis) (z : Vec) : G i *ᵥ lift z = lift (act i z) := by
  ext a
  change (∑ j : Spin, G i a j * (z j : ℝ)) = ((sign i a * z (perm i a) : ℤ) : ℝ)
  simp_rw [gamma_entry]
  rw [Finset.sum_eq_single (perm i a)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

def realT (z : RealVec) : RealVec := G 0 *ᵥ (G 1 *ᵥ (G 2 *ᵥ z))

def realA (i : Axis) (z : RealVec) : RealVec := G i *ᵥ z

def realMass (i : Axis) (z : RealVec) : RealVec :=
  fun a => (weight i : ℝ) * (G i *ᵥ realT z) a

def realBracket (i j : Axis) (z : RealVec) : RealVec :=
  fun a => -(G i *ᵥ (G j *ᵥ z)) a

/-- The normalized numerator vectors differ by a factor 2; these theorems
retain the exact integer normalization rather than rounding by a norm. -/
theorem realT_eq (z : Vec) : realT (lift z) = lift (tAct z) := by
  simp only [realT, gamma_act, tAct]

theorem realMass_eq (i : Axis) (z : Vec) : realMass i (lift z) = lift (mass i z) := by
  ext a
  simp only [realMass, realT_eq, gamma_act, lift, mass, Int.cast_mul]

theorem realBracket_eq (i j : Axis) (z : Vec) :
    realBracket i j (lift z) = lift (bracket i j z) := by
  ext a
  simp only [realBracket, gamma_act, lift, bracket, Int.cast_neg]

def realDot (x y : RealVec) : ℝ := ∑ a, x a * y a

theorem realDot_eq (x y : Vec) : realDot (lift x) (lift y) = (dot x y : ℝ) := by
  simp [realDot, lift, dot]

def realR (z : RealVec) (i j : Axis) : ℝ := realDot (realA i z) (realMass j z)

theorem real_rotation_table (k : Fin 3) (i j : Axis) :
    realR (lift (v k)) i j = (rExpected k i j : ℝ) := by
  rw [realR, realA, gamma_act, realMass_eq, realDot_eq]
  exact congrArg (fun x : ℤ => (x : ℝ)) (rotation_table k i j)

theorem real_mass_gram (k : Fin 3) (i j : Axis) :
    realDot (realMass i (lift (v k))) (realMass j (lift (v k))) =
      ((if i = j then 4 * weight i ^ 2 else 0 : ℤ) : ℝ) := by
  rw [realMass_eq, realMass_eq, realDot_eq, mass_gram]

theorem real_spinor_norm (k : Fin 3) : realDot (lift (v k)) (lift (v k)) = 4 := by
  rw [realDot_eq, spinor_norm]
  norm_num

theorem real_cyclic_mass (s : Fin 3) (i j k : Axis) (hij : i < j) (hjk : j < k) :
    realDot (realBracket i j (lift (v s))) (realMass k (lift (v s))) +
      realDot (realBracket j k (lift (v s))) (realMass i (lift (v s))) -
      realDot (realBracket i k (lift (v s))) (realMass j (lift (v s))) =
      ((if i = 0 ∧ j = 1 ∧ k = 2 then -24 else 0 : ℤ) : ℝ) := by
  simp only [realBracket_eq, realMass_eq, realDot_eq, ← Int.cast_add, ← Int.cast_sub]
  exact congrArg (fun x : ℤ => (x : ℝ)) (cyclic_mass s i j k hij hjk)

theorem real_torus_fixed (a : Spin) :
    (G 0 *ᵥ (G 1 *ᵥ lift u)) a = (G 3 *ᵥ (G 4 *ᵥ lift u)) a ∧
    (G 0 *ᵥ (G 1 *ᵥ lift u)) a = (G 5 *ᵥ (G 6 *ᵥ lift u)) a ∧
    (G 0 *ᵥ (G 1 *ᵥ lift u)) a = (G 7 *ᵥ (G 8 *ᵥ lift u)) a := by
  simp only [gamma_act, lift]
  exact ⟨congrArg (fun x : ℤ => (x : ℝ)) (torus_fixed_34 a),
    congrArg (fun x : ℤ => (x : ℝ)) (torus_fixed_56 a),
    congrArg (fun x : ℤ => (x : ℝ)) (torus_fixed_78 a)⟩

def realSkewKM (z : RealVec) (p q : Spin) : ℝ :=
  2 * ∑ i : Axis, (realA i z p * realMass i z q - realA i z q * realMass i z p)

theorem realSkewKM_eq (z : Vec) (p q : Spin) :
    realSkewKM (lift z) p q = (skewKM z p q : ℝ) := by
  simp [realSkewKM, realA, gamma_act, realMass_eq, lift, skewKM]

/-- All entries of the kinetic/mass skew contraction, now in the real gamma model. -/
theorem real_skew_contraction (k : Fin 3) (p q : Spin) :
    realSkewKM (lift (v k)) p q =
      -12 * realT (lift (basis q)) p -
      ((planeCoeff k 0 1 : ℝ) * (G 0 *ᵥ (G 1 *ᵥ lift (basis q))) p +
       (planeCoeff k 3 4 : ℝ) * (G 3 *ᵥ (G 4 *ᵥ lift (basis q))) p +
       (planeCoeff k 5 6 : ℝ) * (G 5 *ᵥ (G 6 *ᵥ lift (basis q))) p +
       (planeCoeff k 7 8 : ℝ) * (G 7 *ᵥ (G 8 *ᵥ lift (basis q))) p) := by
  have h := congrArg (fun x : ℤ => (x : ℝ)) (skew_contraction k p q)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_neg] at h
  simpa only [realSkewKM_eq, realT_eq, gamma_act, lift, tEntry, twoEntry] using h

/-- The real unit polarizations, with the exact scale 1/2. -/
noncomputable def unitV (k : Fin 3) : RealVec := fun a => lift (v k) a / 2

theorem unitV_norm (k : Fin 3) : realDot (unitV k) (unitV k) = 1 := by
  have h := real_spinor_norm k
  change (∑ a : Spin, lift (v k) a * lift (v k) a) = 4 at h
  change (∑ a : Spin, lift (v k) a / 2 * (lift (v k) a / 2)) = 1
  have hterm (a : Spin) : lift (v k) a / 2 * (lift (v k) a / 2) =
      (1/4 : ℝ) * (lift (v k) a * lift (v k) a) := by ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, h]
  norm_num

/-- Kinetic row convention in the original AlgebraData charge. -/
theorem literal_gamma_row {N : ℕ} (M : OAI.BFSSQuantum.AlgebraData N)
    (hG : ∀ i, M.gamma i = G i) (i : Axis) (z : Vec) :
    lift z ᵥ* M.gamma i = lift (act i z) := by
  rw [hG i, ← Matrix.mulVec_transpose, FCP.BFSSGamma9.gamma_symmetric i]
  exact gamma_act i z

/-- For distinct indices the row of the literal gammaTwo in AlgebraData.charge
is minus the ordered product acting on the real column. -/
theorem literal_gammaTwo_row {N : ℕ} (M : OAI.BFSSQuantum.AlgebraData N)
    (hG : ∀ i, M.gamma i = G i) (i j : Axis) (hij : i ≠ j) (z : Vec) :
    lift z ᵥ* M.gammaTwo i j = lift (bracket i j z) := by
  have hc : G j * G i = -(G i * G j) := by
    have h := FCP.BFSSGamma9.gamma_clifford i j
    simp [hij] at h
    exact eq_neg_of_add_eq_zero_right h
  have hg : M.gammaTwo i j = G i * G j := by
    unfold OAI.BFSSQuantum.AlgebraData.gammaTwo
    rw [hG i, hG j, hc, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  have ht : (G i * G j).transpose = -(G i * G j) := by
    rw [Matrix.transpose_mul, FCP.BFSSGamma9.gamma_symmetric j,
      FCP.BFSSGamma9.gamma_symmetric i, hc]
  rw [hg, ← Matrix.mulVec_transpose, ht, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
  ext a
  simp only [gamma_act, Pi.neg_apply, lift, bracket, Int.cast_neg]

end FCP.BMNR1

#print axioms FCP.BMNR1.gamma_entry
#print axioms FCP.BMNR1.gamma_act
#print axioms FCP.BMNR1.realT_eq
#print axioms FCP.BMNR1.realMass_eq
#print axioms FCP.BMNR1.realBracket_eq
#print axioms FCP.BMNR1.realDot_eq
#print axioms FCP.BMNR1.real_rotation_table
#print axioms FCP.BMNR1.real_mass_gram
#print axioms FCP.BMNR1.real_spinor_norm
#print axioms FCP.BMNR1.real_cyclic_mass
#print axioms FCP.BMNR1.real_torus_fixed

#print axioms FCP.BMNR1.realSkewKM_eq
#print axioms FCP.BMNR1.real_skew_contraction
#print axioms FCP.BMNR1.unitV_norm

#print axioms FCP.BMNR1.literal_gamma_row
#print axioms FCP.BMNR1.literal_gammaTwo_row
