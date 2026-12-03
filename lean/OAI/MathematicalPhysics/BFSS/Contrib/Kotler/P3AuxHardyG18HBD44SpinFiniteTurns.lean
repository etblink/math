import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18FSpinRotation
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD7RealPlaneRotations
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Complex.Module

/-! Identify the finite spin exponential at the two angles used in moment compression. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD44
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSP3AuxHardyG18B FCP.BFSSP3AuxHardyG18F FCP.BFSSP3AuxHardyG18HBD7
open scoped Matrix.Norms.Operator

private theorem exp_smul_square_neg_one {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [Algebra ℚ A] (J : A) (hJ : J * J = -1) (t : ℝ) :
    NormedSpace.exp (t • J) = Real.cos t • (1 : A) + Real.sin t • J := by
  let F : ℂ →ₐ[ℝ] A := Complex.liftAux J hJ
  have hF : Continuous F := by
    change Continuous (fun z : ℂ => algebraMap ℝ A z.re + z.im • J)
    simp only [Algebra.algebraMap_eq_smul_one]
    exact (Complex.continuous_re.smul continuous_const).add
      (Complex.continuous_im.smul continuous_const)
  have hI : F Complex.I = J := Complex.liftAux_apply_I J hJ
  have hscalar (x : ℝ) : (x : ℂ) * Complex.I = x • Complex.I :=
    (Algebra.smul_def x Complex.I).symm
  have hcos : F (Real.cos t : ℂ) = Real.cos t • (1 : A) :=
    (F.commutes (Real.cos t)).trans (Algebra.algebraMap_eq_smul_one (Real.cos t))
  calc
    NormedSpace.exp (t • J) = F (Complex.exp ((t : ℂ) * Complex.I)) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.map_exp F hF, hscalar t, map_smul, hI]
    _ = _ := by
      rw [Complex.exp_ofReal_mul_I, hscalar (Real.sin t), map_add, map_smul, hI, hcos]

#check exp_smul_square_neg_one

private def complexify : GammaMatrix →+* CMat := Complex.ofRealHom.mapMatrix

private theorem realBivector_sq (M : AlgebraData 2) (i : SpaceIndex) (hi : i ≠ 8) :
    (M.gamma i * M.gamma 8) * (M.gamma i * M.gamma 8) = -1 := by
  let B : GammaMatrix := M.gamma i * M.gamma 8
  have h : complexify (B * B) = complexify (-1) := by
    rw [map_mul, map_neg, map_one]
    exact halfSpin_sq M i hi
  apply Matrix.ext
  intro a b
  exact Complex.ofReal_injective (congrArg (fun C : CMat => C a b) h)

private theorem spinRotation_trig (M : AlgebraData 2) (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) :
    realSpinPlaneRotation M i t =
      Real.cos (t / 2) • (1 : GammaMatrix) + Real.sin (t / 2) • (M.gamma i * M.gamma 8) := by
  rw [realSpinPlaneRotation, sourceSpinPlaneGenerator, M.sourceGammaTwo_eq_mul i 8 hi,
    smul_smul, show t * (1 / 2 : ℝ) = t / 2 by ring]
  exact exp_smul_square_neg_one (M.gamma i * M.gamma 8) (realBivector_sq M i hi) (t / 2)

#check spinRotation_trig

private theorem complexify_real_smul (t : ℝ) (B : GammaMatrix) :
    complexify (t • B) = t • complexify B := by
  apply Matrix.ext
  intro a b
  change (↑(t * B a b) : ℂ) = t • (↑(B a b) : ℂ)
  rw [Algebra.smul_def]
  exact Complex.ofReal_mul _ _

/-- The finite spin factor at the spatial half turn is the source Clifford product. -/
theorem realSpinPlaneRotation_pi_map (M : AlgebraData 2) (i : SpaceIndex) (hi : i ≠ 8) :
    (realSpinPlaneRotation M i Real.pi).map Complex.ofReal = halfSpin M i := by
  simp only [spinRotation_trig M i hi, Real.cos_pi_div_two, Real.sin_pi_div_two,
    zero_smul, one_smul, zero_add, halfSpin]

#print axioms realSpinPlaneRotation_pi_map

/-- The finite spin factor at the positive spatial quarter turn uses the positive bivector sign. -/
theorem realSpinPlaneRotation_pi_div_two_map (M : AlgebraData 2) (i : SpaceIndex) (hi : i ≠ 8) :
    (realSpinPlaneRotation M i (Real.pi / 2)).map Complex.ofReal = quarterSpin M i := by
  have hangle : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  have hs : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    apply (eq_div_iff (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)))).mpr
    calc
      Real.sqrt 2 / 2 * Real.sqrt 2 = Real.sqrt 2 ^ 2 / 2 := by ring
      _ = 1 := by norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [spinRotation_trig M i hi, hangle, Real.cos_pi_div_four, Real.sin_pi_div_four, hs,
    ← smul_add, quarterSpin, ite_eq_right hi]
  change complexify ((1 / Real.sqrt 2 : ℝ) • ((1 : GammaMatrix) + M.gamma i * M.gamma 8)) =
    (1 / Real.sqrt 2 : ℝ) • ((1 : CMat) + complexify (M.gamma i * M.gamma 8))
  rw [complexify_real_smul, map_add, map_one]

#print axioms realSpinPlaneRotation_pi_div_two_map
end
end FCP.BFSSP3AuxHardyG18HBD44
