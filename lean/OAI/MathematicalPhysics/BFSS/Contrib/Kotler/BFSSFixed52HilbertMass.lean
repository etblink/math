import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52GaussianProfile
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Batteries.Tactic.OpenPrivate

/-! The literal Gaussian trial has a continuous representative in the original full Hilbert space. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
noncomputable section
open OAI.BFSSQuantum
open MeasureTheory Metric Set Filter
open scoped BigOperators Topology

open private projectionSq in profileQuadratic
open private gram in invariantU
open private colorSquare phiNumerator in phiOperator
open private h3Contraction in h3Operator
open private colorSymmetricCube traceInsertion swapTensor in orderedH3Tensor
open private delta in traceInsertion

private theorem continuous_invariantS :
    Continuous (invariantS ∘ trialCoordinates) := by
  change Continuous (fun X : Boson 2 => invariantS (trialCoordinates X))
  unfold invariantS
  fun_prop [trialCoordinates]

private theorem continuous_invariantU :
    Continuous (invariantU ∘ trialCoordinates) := by
  change Continuous (fun X : Boson 2 => invariantU (trialCoordinates X))
  unfold invariantU gram
  fun_prop [trialCoordinates]

theorem gaussianProfile_continuous (w : ℚ × ℚ) : Continuous (gaussianProfile w) := by
  let f (X : Boson 2) (n : ProfileSphere) :=
    Real.exp (-profileQuadratic w n (trialCoordinates X) / 2)
  have hf : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f profileQuadratic projectionSq invariantS trialCoordinates
    fun_prop
  change Continuous (fun X => ∫ n, f X n ∂profileSphereMeasure)
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := profileSphereMeasure) hf isCompact_univ)

private theorem gaussianProfile_nonneg (w : ℚ × ℚ) (X : Boson 2) :
    0 ≤ gaussianProfile w X :=
  integral_nonneg (fun _ => (Real.exp_pos _).le)

private theorem invariantS_norm (X : Boson 2) :
    invariantS (trialCoordinates X) = ‖X‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [invariantS, trialCoordinates, Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
  rfl

private theorem familyOperator_continuous {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (K : TrialColor → SpaceIndex → A) (f : Family) (p : ℕ) :
    Continuous (fun X : Boson 2 => familyOperator K f p (trialCoordinates X)) := by
  have hZ : Continuous (fun X : Boson 2 => coreZ K (trialCoordinates X)) := by
    unfold coreZ
    fun_prop [trialCoordinates]
  have hS : Continuous (fun X : Boson 2 => invariantS (trialCoordinates X)) :=
    continuous_invariantS
  have hPhi : Continuous (fun X : Boson 2 => phiOperator K (trialCoordinates X)) := by
    unfold phiOperator phiNumerator colorSquare colorEntry
    fun_prop [trialCoordinates]
  have hTensor (a b c : TrialColor) (i j k : SpaceIndex) :
      Continuous (fun X : Boson 2 => orderedH3Tensor (trialCoordinates X) a b c (i, j, k)) := by
    simp only [orderedH3Tensor, swapTensor, traceInsertion, colorSymmetricCube, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    fun_prop [trialCoordinates]
  have hH3 : Continuous (fun X : Boson 2 => h3Operator K (trialCoordinates X)) := by
    unfold h3Operator h3Contraction
    fun_prop (disch := exact hTensor _ _ _ _ _ _)
  cases f <;> simp only [familyOperator, coreY] <;> fun_prop

private theorem originalTrialCore_continuous (M : AlgebraData 2) (v : Fermion 2)
    (f : Family) (p : ℕ) : Continuous (originalTrialCore M v f p) := by
  have h := familyOperator_continuous
    (fun a i => (originalTrialK M a i).restrictScalars ℝ) f p
  exact Continuous.clm_apply h continuous_const

private def originalRow (M : AlgebraData 2) (v : Fermion 2) (r : Row) :
    Boson 2 → Fermion 2 :=
  rowPolynomial (invariantS ∘ trialCoordinates) (invariantU ∘ trialCoordinates)
    (originalTrialCore M v) r

private theorem originalRow_continuous (M : AlgebraData 2) (v : Fermion 2) (r : Row) :
    Continuous (originalRow M v r) := by
  unfold originalRow rowPolynomial
  exact ((continuous_invariantS.pow r.sPower).mul (continuous_invariantU.pow r.uPower)).smul
    (originalTrialCore_continuous M v r.family r.power)

private theorem originalRow_smul (M : AlgebraData 2) (v : Fermion 2) (r : Row)
    (t : ℝ) (X : Boson 2) :
    originalRow M v r (t • X) = t ^ r.polynomialDegree • originalRow M v r X := by
  unfold originalRow rowPolynomial
  simp only [Function.comp_apply, trialCoordinates_smul, invariantS_smul, invariantU_smul,
    originalTrialCore_smul, mul_pow, smul_smul, Row.polynomialDegree, pow_add, pow_mul]
  ring_nf

private def literalSection (M : AlgebraData 2) (v : Fermion 2) (r : Row) (X : Boson 2) :
    Fermion 2 :=
  ((r.coefficient : ℝ) * gaussianProfile (widths r.width) X) • originalRow M v r X

private theorem literalSection_continuous (M : AlgebraData 2) (v : Fermion 2) (r : Row) :
    Continuous (literalSection M v r) :=
  (continuous_const.mul (gaussianProfile_continuous (widths r.width))).smul
    (originalRow_continuous M v r)

theorem originalGaussianTrial_continuous (M : AlgebraData 2) (v : Fermion 2) :
    Continuous (originalGaussianTrial M v) := by
  change Continuous (fun X : Boson 2 => (rows.map (fun r => literalSection M v r X)).sum)
  generalize rows = rs
  induction rs with
  | nil => exact continuous_const
  | cons r rs ih =>
    change Continuous (literalSection M v r + fun X => (rs.map (fun s => literalSection M v s X)).sum)
    exact (literalSection_continuous M v r).add ih

private theorem originalRow_norm_le (M : AlgebraData 2) (v : Fermion 2) (r : Row)
    (hd : 0 < r.polynomialDegree) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : Boson 2,
      ‖originalRow M v r X‖ ≤ C * ‖X‖ ^ r.polynomialDegree := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Boson 2) 1).bddAbove_image
    (originalRow_continuous M v r).norm.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun X => ?_⟩
  by_cases hz : X = 0
  · subst X
    have h0 := originalRow_smul M v r 0 (0 : Boson 2)
    rw [zero_smul, zero_pow hd.ne', zero_smul] at h0
    simp only [h0, norm_zero, zero_pow hd.ne', mul_zero, le_refl]
  · have hn : ‖X‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    let Y : Boson 2 := ‖X‖⁻¹ • X
    have hY : Y ∈ sphere (0 : Boson 2) 1 :=
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hz)
    have hXY : ‖X‖ • Y = X := by
      dsimp only [Y]
      rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    calc
      ‖originalRow M v r X‖ = ‖X‖ ^ r.polynomialDegree * ‖originalRow M v r Y‖ := by
        conv_lhs => rw [← hXY, originalRow_smul]
        rw [norm_smul_of_nonneg (by positivity)]
      _ ≤ ‖X‖ ^ r.polynomialDegree * max C 0 :=
        mul_le_mul_of_nonneg_left ((hC (mem_image_of_mem _ hY)).trans (le_max_left _ _)) (by positivity)
      _ = _ := mul_comm _ _

private theorem integrable_radialGaussian (d : ℕ) :
    Integrable (fun X : Boson 2 => ‖X‖ ^ (2 * d) * Real.exp (-(29 / 20 : ℝ) * ‖X‖ ^ 2))
      (volume : Measure (Boson 2)) := by
  let f (t : ℝ) := t ^ (2 * d) * Real.exp (-(29 / 20 : ℝ) * t ^ 2)
  change Integrable (fun X : Boson 2 => f ‖X‖) volume
  have hne : (EuclideanSpace.single ((0 : SpaceIndex), (0 : TrialColor)) 1 : Boson 2) ≠ 0 := by
    simp
  let _ : Nontrivial (Boson 2) := ⟨⟨_, 0, hne⟩⟩
  apply (integrable_fun_norm_addHaar (volume : Measure (Boson 2)) (f := f)).2
  let k := Module.finrank ℝ (Boson 2) - 1 + 2 * d
  refine (integrableOn_rpow_mul_exp_neg_mul_sq (b := 29 / 20) (by norm_num)
    (s := (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k])).congr_fun ?_ measurableSet_Ioi
  intro t _
  dsimp only
  rw [Real.rpow_natCast]
  simp only [k, f, smul_eq_mul, pow_add, mul_assoc]

private theorem literalSection_memLp (M : AlgebraData 2) (v : Fermion 2) (r : Row)
    (hr : r ∈ rows) :
    MemLp (literalSection M v r) 2 (volume : Measure (Boson 2)) := by
  obtain ⟨C, hC, hrow⟩ := originalRow_norm_le M v r
    ((rows_valid.2 r hr).2.1 ▸ (rows_valid.2 r hr).1)
  let A := |(r.coefficient : ℝ)| * C
  have hupper (X : Boson 2) :
      ‖literalSection M v r X‖ ≤
        A * (‖X‖ ^ r.polynomialDegree * Real.exp (-(29 / 40 : ℝ) * ‖X‖ ^ 2)) := by
    have hg := gaussianProfile_le r.width X
    rw [invariantS_norm] at hg
    have hg0 := gaussianProfile_nonneg (widths r.width) X
    unfold literalSection
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hg0]
    calc
      _ ≤ (|(r.coefficient : ℝ)| * Real.exp (-(29 / 40 : ℝ) * ‖X‖ ^ 2)) *
          (C * ‖X‖ ^ r.polynomialDegree) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hg (abs_nonneg _)) (hrow X)
          (norm_nonneg _) (by positivity)
      _ = _ := by unfold A; ring
  have hcont := literalSection_continuous M v r
  apply (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2
  refine ((integrable_radialGaussian r.polynomialDegree).const_mul (A ^ 2)).mono'
    (hcont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun X => ?_)
  have hs := pow_le_pow_left₀ (norm_nonneg _) (hupper X) 2
  have hExp : (2 : ℝ) * (-(29 / 40 : ℝ) * ‖X‖ ^ 2) = -(29 / 20 : ℝ) * ‖X‖ ^ 2 := by ring
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa only [mul_pow, ← pow_mul, Nat.mul_comm r.polynomialDegree 2,
    ← Real.exp_nat_mul, Nat.cast_ofNat, hExp] using hs

theorem originalGaussianTrial_memLp (M : AlgebraData 2) (v : Fermion 2) :
    MemLp (originalGaussianTrial M v) 2 (volume : Measure (Boson 2)) := by
  change MemLp (fun X : Boson 2 => (rows.map (fun r => literalSection M v r X)).sum) 2 volume
  have h (rs : List Row) (sub : ∀ r ∈ rs, r ∈ rows) :
      MemLp (fun X : Boson 2 => (rs.map (fun r => literalSection M v r X)).sum) 2 volume := by
    induction rs with
    | nil => exact MemLp.zero
    | cons r rs ih =>
      change MemLp (literalSection M v r + fun X => (rs.map (fun s => literalSection M v s X)).sum)
        2 volume
      exact (literalSection_memLp M v r (sub r List.mem_cons_self)).add
        (ih (fun s hs => sub s (List.mem_cons_of_mem _ hs)))
  exact h rows (fun _ hm => hm)

#print axioms gaussianProfile_continuous
#print axioms originalGaussianTrial_continuous
#print axioms originalGaussianTrial_memLp

end
end FCP.BFSSFixed52
