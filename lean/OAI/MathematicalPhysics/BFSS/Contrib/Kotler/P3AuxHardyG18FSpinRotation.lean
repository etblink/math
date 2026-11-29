import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18ESignedSpatialRotation

/-! G18F: the actual half and positive quarter spin matrices from source
Clifford data. The square of the quarter matrix fixes the half-turn sign.
No new Clifford representation or matrix-exponential theorem. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18F
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18B

private def complexify : GammaMatrix →+* CMat :=
  Complex.ofRealHom.mapMatrix

private def complexGamma (M : AlgebraData 2) (i : SpaceIndex) : CMat :=
  complexify (M.gamma i)

def halfSpin (M : AlgebraData 2) (i : SpaceIndex) : CMat :=
  (M.gamma i * M.gamma 8).map Complex.ofReal

def quarterSpin (M : AlgebraData 2) (i : SpaceIndex) : CMat :=
  if i = 8 then 1 else (1 / Real.sqrt 2 : ℝ) • (1 + halfSpin M i)

private theorem complexGamma_sq (M : AlgebraData 2) (i : SpaceIndex) :
    complexGamma M i * complexGamma M i = 1 := by
  change complexify (M.gamma i) * complexify (M.gamma i) = 1
  simpa only [map_mul, map_one] using
    congrArg complexify (OAI.BFSSGamma.gamma_sq M.gamma M.gamma_clifford i)

private theorem complexGamma_anti (M : AlgebraData 2) (i j : SpaceIndex)
    (hij : i ≠ j) :
    complexGamma M i * complexGamma M j = -(complexGamma M j * complexGamma M i) := by
  change complexify (M.gamma i) * complexify (M.gamma j) =
    -(complexify (M.gamma j) * complexify (M.gamma i))
  simpa only [map_mul, map_neg] using
    congrArg complexify (OAI.BFSSGamma.gamma_anti M.gamma M.gamma_clifford hij)

private theorem complexGamma_adj (M : AlgebraData 2) (i : SpaceIndex) :
    (complexGamma M i).conjTranspose = complexGamma M i := by
  apply Matrix.ext
  intro a b
  have hs : (M.gamma i).transpose = M.gamma i := M.gamma_symmetric i
  have hab : M.gamma i b a = M.gamma i a b :=
    congrArg (fun A : GammaMatrix => A a b) hs
  change star (↑(M.gamma i b a) : ℂ) = ↑(M.gamma i a b)
  rw [hab]
  simp only [Complex.star_def, Complex.conj_ofReal]

private theorem halfSpin_eq (M : AlgebraData 2) (i : SpaceIndex) :
    halfSpin M i = complexGamma M i * complexGamma M 8 := by
  change complexify (M.gamma i * M.gamma 8) =
    complexify (M.gamma i) * complexify (M.gamma 8)
  exact map_mul complexify _ _

private theorem halfSpin_adj (M : AlgebraData 2) (i : SpaceIndex) (hi : i ≠ 8) :
    (halfSpin M i).conjTranspose = -(halfSpin M i) := by
  simp only [halfSpin_eq, Matrix.conjTranspose_mul, complexGamma_adj]
  exact complexGamma_anti M 8 i (Ne.symm hi)

/-- The source half-spin product is unitary, including i=8. -/
theorem halfSpin_unitary (M : AlgebraData 2) (i : SpaceIndex) :
    halfSpin M i * (halfSpin M i).conjTranspose = 1 := by
  simp only [halfSpin_eq, Matrix.conjTranspose_mul, complexGamma_adj]
  calc
    _ = complexGamma M i * (complexGamma M 8 * complexGamma M 8) *
        complexGamma M i := by simp only [mul_assoc]
    _ = 1 := by simp only [complexGamma_sq, mul_one, one_mul]

/-- On a nondegenerate plane the source half-spin product squares to -I. -/
theorem halfSpin_sq (M : AlgebraData 2) (i : SpaceIndex) (hi : i ≠ 8) :
    halfSpin M i * halfSpin M i = -1 := by
  rw [halfSpin_eq]
  calc
    _ = complexGamma M i * (complexGamma M 8 * complexGamma M i) *
        complexGamma M 8 := by simp only [mul_assoc]
    _ = -((complexGamma M i * complexGamma M i) *
        (complexGamma M 8 * complexGamma M 8)) := by
      rw [complexGamma_anti M 8 i (Ne.symm hi)]
      simp only [mul_neg, neg_mul, mul_assoc]
    _ = -1 := by simp only [complexGamma_sq, one_mul]

private theorem quarterScale_mul :
    (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
  rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The actual positive quarter-spin matrix is unitary. -/
theorem quarterSpin_unitary (M : AlgebraData 2) (i : SpaceIndex) :
    (quarterSpin M i).conjTranspose * quarterSpin M i = 1 := by
  by_cases hi : i = 8
  · simp [quarterSpin, hi]
  · rw [quarterSpin, ite_eq_right hi]
    simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, halfSpin_adj M i hi]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, quarterScale_mul]
    have hp : ((1 : CMat) + -halfSpin M i) * (1 + halfSpin M i) =
        (2 : ℝ) • (1 : CMat) := by
      simp only [add_mul, mul_add, one_mul, mul_one, neg_mul, halfSpin_sq M i hi, neg_neg]
      rw [two_smul]
      abel
    rw [hp, smul_smul]
    norm_num

/-- The positive quarter-spin matrix squares to the source half-spin
matrix, with no negative-sign ambiguity in the choice of bivector. -/
theorem quarterSpin_sq (M : AlgebraData 2) (i : SpaceIndex) :
    quarterSpin M i * quarterSpin M i = halfSpin M i := by
  by_cases hi : i = 8
  · subst i
    simp only [quarterSpin, ite_true, one_mul, halfSpin_eq, complexGamma_sq]
  · rw [quarterSpin, ite_eq_right hi, smul_mul_assoc, mul_smul_comm, smul_smul,
      quarterScale_mul]
    have hp : ((1 : CMat) + halfSpin M i) * (1 + halfSpin M i) =
        (2 : ℝ) • halfSpin M i := by
      simp only [add_mul, mul_add, one_mul, mul_one, halfSpin_sq M i hi]
      rw [two_smul]
      abel
    rw [hp, smul_smul]
    norm_num

#print axioms halfSpin_unitary
#print axioms halfSpin_sq
#print axioms quarterSpin_unitary
#print axioms quarterSpin_sq
end
end FCP.BFSSP3AuxHardyG18F
