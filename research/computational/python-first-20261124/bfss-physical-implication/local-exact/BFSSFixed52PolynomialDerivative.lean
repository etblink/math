import diagnostics.Fixed52ExchangeChunks.GaussianDerivative

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52PolynomialDerivative
noncomputable section

open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSFixed52GaussianDerivative
open MeasureTheory Metric Set
open scoped BigOperators

open private gram in invariantU
open private colorSquare phiNumerator in phiOperator
open private h3Contraction in h3Operator
open private colorSymmetricCube traceInsertion swapTensor in orderedH3Tensor
open private delta in traceInsertion
open private originalRow originalRow_smul literalSection from OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52HilbertMass

theorem invariantS_contDiff :
    ContDiff ℝ 1 (invariantS ∘ trialCoordinates) := by
  change ContDiff ℝ 1 (fun X : Boson 2 => invariantS (trialCoordinates X))
  unfold invariantS
  fun_prop [trialCoordinates]

theorem invariantU_contDiff :
    ContDiff ℝ 1 (invariantU ∘ trialCoordinates) := by
  change ContDiff ℝ 1 (fun X : Boson 2 => invariantU (trialCoordinates X))
  unfold invariantU gram
  fun_prop [trialCoordinates]

theorem familyOperator_contDiff {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (K : TrialColor → SpaceIndex → A) (f : Family) (p : ℕ) :
    ContDiff ℝ 1 (fun X : Boson 2 => familyOperator K f p (trialCoordinates X)) := by
  have hZ : ContDiff ℝ 1 (fun X : Boson 2 => coreZ K (trialCoordinates X)) := by
    unfold coreZ
    fun_prop [trialCoordinates]
  have hS : ContDiff ℝ 1 (fun X : Boson 2 => invariantS (trialCoordinates X)) :=
    invariantS_contDiff
  have hPhi : ContDiff ℝ 1 (fun X : Boson 2 => phiOperator K (trialCoordinates X)) := by
    unfold phiOperator phiNumerator colorSquare colorEntry
    fun_prop [trialCoordinates]
  have hTensor (a b c : TrialColor) (i j k : SpaceIndex) :
      ContDiff ℝ 1 (fun X : Boson 2 => orderedH3Tensor (trialCoordinates X) a b c (i,j,k)) := by
    simp only [orderedH3Tensor, swapTensor, traceInsertion, colorSymmetricCube, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    fun_prop [trialCoordinates]
  have hH3 : ContDiff ℝ 1 (fun X : Boson 2 => h3Operator K (trialCoordinates X)) := by
    unfold h3Operator h3Contraction
    fun_prop (disch := exact hTensor _ _ _ _ _ _)
  cases f <;> simp only [familyOperator, coreY] <;> fun_prop

theorem originalTrialCore_contDiff (M : AlgebraData 2) (v : Fermion 2)
    (f : Family) (p : ℕ) : ContDiff ℝ 1 (originalTrialCore M v f p) := by
  have h := familyOperator_contDiff
    (fun a i => (originalTrialK M a i).restrictScalars ℝ) f p
  exact h.clm_apply contDiff_const

theorem originalRow_contDiff (M : AlgebraData 2) (v : Fermion 2) (r : Row) :
    ContDiff ℝ 1 (originalRow M v r) := by
  unfold originalRow rowPolynomial
  exact ((invariantS_contDiff.pow r.sPower).mul (invariantU_contDiff.pow r.uPower)).smul
    (originalTrialCore_contDiff M v r.family r.power)

/-- Differentiate a scaling identity before specializing to the large fermion carrier. -/
theorem homogeneous_fderiv_scaled {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : E → V) (d : ℕ) (hP : Differentiable ℝ P)
    (hs : ∀ (t : ℝ) (X : E), P (t • X) = t ^ d • P X)
    (t : ℝ) (X : E) :
    t • fderiv ℝ P (t • X) = t ^ d • fderiv ℝ P X := by
  let L : E →L[ℝ] E := t • ContinuousLinearMap.id ℝ E
  have hL : HasFDerivAt (fun Y : E => t • Y) L X := L.hasFDerivAt
  have h1 := (hP (t • X)).hasFDerivAt.comp X hL
  have h2 := (hP X).hasFDerivAt.const_smul (t ^ d)
  have he : P ∘ (fun Y : E => t • Y) = t ^ d • P := by
    funext Y
    exact hs t Y
  rw [he] at h1
  have hc := h1.fderiv.symm.trans h2.fderiv
  have hcomp : (fderiv ℝ P (t • X)).comp L = t • fderiv ℝ P (t • X) := by
    ext Y
    simp [L]
  exact hcomp.symm.trans hc

/-- Compactness and homogeneous scaling give the degree-minus-one derivative bound. -/
theorem homogeneous_fderiv_bound {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : E → V) (d : ℕ) (hd : 0 < d) (hP : ContDiff ℝ 1 P)
    (hs : ∀ (t : ℝ) (X : E), P (t • X) = t ^ d • P X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : E, ‖fderiv ℝ P X‖ ≤ C * (1 + ‖X‖) ^ (d - 1) := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : E) 1).bddAbove_image
    (hP.continuous_fderiv (by norm_num)).norm.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun X => ?_⟩
  let t := 1 + ‖X‖
  have ht : 0 < t := by dsimp only [t]; positivity
  let Y := t⁻¹ • X
  have hY : Y ∈ closedBall (0 : E) 1 := by
    change t⁻¹ • X ∈ closedBall (0 : E) 1
    rw [mem_closedBall, dist_zero_right, norm_smul_of_nonneg (inv_nonneg.mpr ht.le)]
    apply (inv_mul_le_iff₀ ht).mpr
    dsimp only [t]
    linarith
  have hXY : t • Y = X := by
    dsimp only [Y]
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hb : ‖fderiv ℝ P Y‖ ≤ max B 0 :=
    (hB (mem_image_of_mem _ hY)).trans (le_max_left _ _)
  have he := homogeneous_fderiv_scaled P d (hP.differentiable (by norm_num)) hs t Y
  rw [hXY] at he
  have hn := congrArg (fun L : E →L[ℝ] V => ‖L‖) he
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.le, abs_of_nonneg (pow_nonneg ht.le d)] at hn
  change ‖fderiv ℝ P X‖ ≤ max B 0 * t ^ (d-1)
  have hle : t * ‖fderiv ℝ P X‖ ≤ t * (max B 0 * t ^ (d-1)) := by
    calc
      t * ‖fderiv ℝ P X‖ = t ^ d * ‖fderiv ℝ P Y‖ := hn
      _ ≤ t ^ d * max B 0 := mul_le_mul_of_nonneg_left hb (pow_nonneg ht.le _)
      _ = t * (max B 0 * t ^ (d-1)) := by
        have hd' : d - 1 + 1 = d := by omega
        have hp : t ^ d = t ^ (d - 1) * t := by
          rw [← pow_succ, hd']
        rw [hp]
        ring
  apply le_of_not_gt
  intro hbad
  exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_left hbad ht)

theorem originalRow_fderiv_bound (M : AlgebraData 2) (v : Fermion 2) (r : Row)
    (hr : r ∈ rows) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : Boson 2,
      ‖fderiv ℝ (originalRow M v r) X‖ ≤ C * (1 + ‖X‖) ^ (r.polynomialDegree - 1) :=
  homogeneous_fderiv_bound (originalRow M v r) r.polynomialDegree
    ((rows_valid.2 r hr).2.1 ▸ (rows_valid.2 r hr).1)
    (originalRow_contDiff M v r) (originalRow_smul M v r)

theorem literalSection_contDiff (M : AlgebraData 2) (v : Fermion 2) (r : Row) :
    ContDiff ℝ 1 (literalSection M v r) :=
  (contDiff_const.mul (gaussianProfile_contDiff_one r.width)).smul
    (originalRow_contDiff M v r)

theorem originalGaussianTrial_contDiff_one (M : AlgebraData 2) (v : Fermion 2) :
    ContDiff ℝ 1 (originalGaussianTrial M v) := by
  change ContDiff ℝ 1 (fun X : Boson 2 => (rows.map (fun r => literalSection M v r X)).sum)
  generalize rows = rs
  induction rs with
  | nil => exact contDiff_const
  | cons r rs ih =>
    change ContDiff ℝ 1 (literalSection M v r + fun X => (rs.map (fun q => literalSection M v q X)).sum)
    exact (literalSection_contDiff M v r).add ih

#print axioms invariantS_contDiff
#print axioms invariantU_contDiff
#print axioms familyOperator_contDiff
#print axioms originalTrialCore_contDiff
#print axioms originalRow_contDiff
#print axioms homogeneous_fderiv_scaled
#print axioms homogeneous_fderiv_bound
#print axioms originalRow_fderiv_bound
#print axioms literalSection_contDiff
#print axioms originalGaussianTrial_contDiff_one

end
end FCP.BFSSFixed52PolynomialDerivative
