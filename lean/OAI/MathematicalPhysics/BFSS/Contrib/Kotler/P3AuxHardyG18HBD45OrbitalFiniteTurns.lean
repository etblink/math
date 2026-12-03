import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18ESignedSpatialRotation
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD8OrbitalPlaneIsometry
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Abel

/-! Evaluate the original orbital finite flow at the two literal signed turns. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD45
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18E FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8
open scoped BigOperators Matrix.Norms.Operator

/-- The exponential rotates on the plane and acts as identity on the complement. -/
private theorem exp_on_plane {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [Algebra ℚ A]
    (P J : A) (hPP : P * P = P) (hPJ : P * J = J) (hJP : J * P = J)
    (hJJ : J * J = -P) (t : ℝ) :
    NormedSpace.exp (t • J) = (1 - P) + Real.cos t • P + Real.sin t • J := by
  let Q := (1 : A) - P
  have hQQ : Q * Q = Q := by simp [Q, sub_mul, mul_sub, hPP]
  have hQP : Q * P = 0 := by simp [Q, sub_mul, hPP]
  have hPQ : P * Q = 0 := by simp [Q, mul_sub, hPP]
  have hQJ : Q * J = 0 := by simp [Q, sub_mul, hPJ]
  have hJQ : J * Q = 0 := by simp [Q, mul_sub, hJP]
  let L : (ℝ × ℂ) →ₗ[ℝ] A :=
    (LinearMap.toSpanSingleton ℝ A Q).comp (LinearMap.fst ℝ ℝ ℂ) +
      (LinearMap.toSpanSingleton ℝ A P).comp (Complex.reLm.comp (LinearMap.snd ℝ ℝ ℂ)) +
      (LinearMap.toSpanSingleton ℝ A J).comp (Complex.imLm.comp (LinearMap.snd ℝ ℝ ℂ))
  have hL (x : ℝ × ℂ) : L x = x.1 • Q + x.2.re • P + x.2.im • J := rfl
  have hOne : L 1 = 1 := by
    rw [hL]
    change (1 : ℝ) • Q + (1 : ℝ) • P + (0 : ℝ) • J = 1
    simp [Q]
  have hMul (x y : ℝ × ℂ) : L (x * y) = L x * L y := by
    rw [hL (x * y), hL x, hL y]
    change (x.1 * y.1) • Q + (x.2 * y.2).re • P + (x.2 * y.2).im • J = _
    have scaled_mul (s r : ℝ) (a b : A) :
        (s • a) * (r • b) = (s * r) • (a * b) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [Complex.mul_re, Complex.mul_im, sub_smul, add_smul]
    simp only [add_mul, mul_add, scaled_mul, hPP, hPJ, hJP, hJJ, hQQ,
      hQP, hPQ, hQJ, hJQ, smul_zero, smul_neg, add_zero, zero_add, sub_eq_add_neg] <;> abel
  let F : (ℝ × ℂ) →ₐ[ℝ] A := AlgHom.ofLinearMap L hOne hMul
  have hF (x : ℝ × ℂ) : F x = x.1 • Q + x.2.re • P + x.2.im • J := hL x
  have hContinuous : Continuous F := by
    change Continuous (fun x : ℝ × ℂ => x.1 • Q + x.2.re • P + x.2.im • J)
    exact ((continuous_fst.smul continuous_const).add
      ((Complex.continuous_re.comp continuous_snd).smul continuous_const)).add
      ((Complex.continuous_im.comp continuous_snd).smul continuous_const)
  let w : ℝ × ℂ := (0, (t : ℂ) * Complex.I)
  have hw : F w = t • J := by
    rw [hF]
    change (0 : ℝ) • Q + (((t : ℂ) * Complex.I).re) • P +
      (((t : ℂ) * Complex.I).im) • J = t • J
    simp only [Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_im, Complex.ofReal_re,
      neg_zero, zero_smul, zero_add]
  have hReal : (NormedSpace.exp w).1 = (1 : ℝ) := by
    rw [Prod.fst_exp]
    exact NormedSpace.exp_zero
  have hComplex : (NormedSpace.exp w).2 = Complex.exp ((t : ℂ) * Complex.I) := by
    rw [Prod.snd_exp, Complex.exp_eq_exp_ℂ]
  calc
    NormedSpace.exp (t • J) = F (NormedSpace.exp w) :=
      (congrArg (fun a : A => NormedSpace.exp a) hw.symm).trans
        (NormedSpace.map_exp F hContinuous w).symm
    _ = (1 - P) + Real.cos t • P + Real.sin t • J := by
      rw [hF, hReal, hComplex, Complex.exp_ofReal_mul_I, one_smul]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add, Q]

#check exp_on_plane

private def planeProjection (i : SpaceIndex) : Matrix SpaceIndex SpaceIndex ℝ :=
  Matrix.single i i 1 + Matrix.single 8 8 1

private theorem plane_products (i : SpaceIndex) (hi : i ≠ 8) :
    planeProjection i * planeProjection i = planeProjection i ∧
    planeProjection i * realSpatialPlaneGenerator i = realSpatialPlaneGenerator i ∧
    realSpatialPlaneGenerator i * planeProjection i = realSpatialPlaneGenerator i ∧
    realSpatialPlaneGenerator i * realSpatialPlaneGenerator i = -planeProjection i := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [planeProjection, add_mul, mul_add, hi, Ne.symm hi]
  · simp [planeProjection, realSpatialPlaneGenerator, add_mul, mul_sub, hi, Ne.symm hi]
  · simp [planeProjection, realSpatialPlaneGenerator, sub_mul, mul_add, hi, Ne.symm hi]
    abel
  · simp [planeProjection, realSpatialPlaneGenerator, sub_mul, mul_sub, hi, Ne.symm hi] <;> abel

private theorem rotation_trig (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) :
    realSpatialPlaneRotation i t =
      (1 - planeProjection i) + Real.cos t • planeProjection i +
        Real.sin t • realSpatialPlaneGenerator i := by
  obtain ⟨hPP, hPJ, hJP, hJJ⟩ := plane_products i hi
  exact exp_on_plane (planeProjection i) (realSpatialPlaneGenerator i) hPP hPJ hJP hJJ t

#check rotation_trig

private theorem rotation_pi (i : SpaceIndex) (hi : i ≠ 8) :
    realSpatialPlaneRotation i Real.pi = 1 - planeProjection i - planeProjection i := by
  rw [rotation_trig i hi, Real.cos_pi, Real.sin_pi, zero_smul, add_zero,
    neg_one_smul, ← sub_eq_add_neg]

private theorem rotation_pi_div_two (i : SpaceIndex) (hi : i ≠ 8) :
    realSpatialPlaneRotation i (Real.pi / 2) = 1 - planeProjection i + realSpatialPlaneGenerator i := by
  rw [rotation_trig i hi, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul,
    add_zero, one_smul]

private theorem rotation_axis8 (t : ℝ) : realSpatialPlaneRotation 8 t = 1 := by
  simp [realSpatialPlaneRotation, realSpatialPlaneGenerator, NormedSpace.exp_zero]

private theorem identity_column_sum (k : SpaceIndex) (X : Boson 2) (C : ColorIndex 2) :
    (∑ l : SpaceIndex, (1 : Matrix SpaceIndex SpaceIndex ℝ) l k * X (l, C)) = X (k, C) := by
  simpa only [Matrix.vecMul_apply_eq_sum, mul_comm] using
    congrFun (Matrix.vecMul_one (fun l : SpaceIndex => X (l, C))) k

private theorem single_column_sum (r c k : SpaceIndex) (X : Boson 2) (C : ColorIndex 2) :
    (∑ l : SpaceIndex, Matrix.single r c (1 : ℝ) l k * X (l, C)) =
      if c = k then X (r, C) else 0 := by
  by_cases h : c = k
  · subst k
    simp [Matrix.single_apply, ite_mul, Finset.sum_ite_eq]
  · simp [h]

/-- The original orbital half turn agrees with the literal spatial sign changes. -/
theorem orbitalPlaneIsometry_pi (i : SpaceIndex) (X : Boson 2) :
    orbitalPlaneIsometry i Real.pi X = halfSpatial i X := by
  apply (WithLp.ofLp_injective 2)
  funext p
  obtain ⟨k, C⟩ := p
  change orbitalPlaneIsometry i Real.pi X (k, C) = halfSpatial i X (k, C)
  by_cases hi : i = 8
  · subst i
    simp [orbitalPlaneIsometry_apply, rotation_axis8, halfSpatial_apply, identity_column_sum]
  · rw [orbitalPlaneIsometry_apply, halfSpatial_apply, ite_eq_right hi, rotation_pi i hi]
    simp only [planeProjection, Matrix.sub_apply, Matrix.add_apply, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, identity_column_sum, single_column_sum]
    by_cases hki : k = i
    · subst k
      simp [Ne.symm hi]
    · by_cases hk8 : k = 8
      · subst k
        simp [hi]
      · simp [hki, hk8, Ne.symm hki, Ne.symm hk8]

#print axioms orbitalPlaneIsometry_pi

/-- The row action of the positive orbital quarter turn gives (-X₈, Xᵢ). -/
theorem orbitalPlaneIsometry_pi_div_two (i : SpaceIndex) (X : Boson 2) :
    orbitalPlaneIsometry i (Real.pi / 2) X = quarterSpatial i X := by
  apply (WithLp.ofLp_injective 2)
  funext p
  obtain ⟨k, C⟩ := p
  change orbitalPlaneIsometry i (Real.pi / 2) X (k, C) = quarterSpatial i X (k, C)
  by_cases hi : i = 8
  · subst i
    simp [orbitalPlaneIsometry_apply, rotation_axis8, quarterSpatial_apply, identity_column_sum]
  · rw [orbitalPlaneIsometry_apply, quarterSpatial_apply, ite_eq_right hi, rotation_pi_div_two i hi]
    simp only [planeProjection, realSpatialPlaneGenerator, Matrix.add_apply, Matrix.sub_apply,
      add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      identity_column_sum, single_column_sum]
    by_cases hki : k = i
    · subst k
      simp [Ne.symm hi]
    · by_cases hk8 : k = 8
      · subst k
        simp [hi, Ne.symm hi]
      · simp [hki, hk8, Ne.symm hki, Ne.symm hk8]

#print axioms orbitalPlaneIsometry_pi_div_two
end
end FCP.BFSSP3AuxHardyG18HBD45
