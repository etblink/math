import BFSSFixed52ProfileSchwartz
import RadialGram
import FiveFamily
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52GaussianProfile

/-! The literal FIXED52 sections as homogeneous fields of temperate growth.

`sec M v l` is the section `l = (width index, degree)` of the literal row list, without its Gaussian
profile. `sec_growth` and `sec_hom` are the two facts that the five-family identity needs, for any
`AlgebraData 2` and any seed.

The growth lemmas `coord_tg` to `core_tg` are copied unchanged from
`local-exact/BFSSFixed52NativeTrialSchwartz.lean`. That module also imports the whole request-value
closure of the original trial (33 modules), which is not needed here. -/

set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false

namespace FCP.ReducedTrial

open MeasureTheory
open scoped InnerProductSpace SchwartzMap
open FCP.BFSSFixed52 OAI.BFSSQuantum
open private colorSymmetricCube traceInsertion swapTensor in FCP.BFSSFixed52.orderedH3Tensor
open private colorSquare phiNumerator in FCP.BFSSFixed52.phiOperator
open private h3Contraction in FCP.BFSSFixed52.h3Operator
open private gram in FCP.BFSSFixed52.invariantU

noncomputable section

theorem coord_tg (i : SpaceIndex) (a : TrialColor) :
    Function.HasTemperateGrowth (fun X : Boson 2 => trialCoordinates X i a) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := SpaceIndex × ColorIndex 2) (i, a)).hasTemperateGrowth

theorem tensor_tg (a b c : TrialColor) (p : SpaceIndex × SpaceIndex × SpaceIndex) :
    Function.HasTemperateGrowth (fun X : Boson 2 => orderedH3Tensor (trialCoordinates X) a b c p) := by
  have h := coord_tg
  unfold orderedH3Tensor swapTensor traceInsertion colorSymmetricCube
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  fun_prop

theorem S_tg : Function.HasTemperateGrowth (fun X : Boson 2 => invariantS (trialCoordinates X)) := by
  have h := coord_tg
  unfold invariantS
  fun_prop

theorem U_tg : Function.HasTemperateGrowth (fun X : Boson 2 => invariantU (trialCoordinates X)) := by
  have h := coord_tg
  unfold invariantU gram
  fun_prop

section Ops

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (K : TrialColor → SpaceIndex → A)

theorem Z_tg : Function.HasTemperateGrowth (fun X : Boson 2 => coreZ K (trialCoordinates X)) := by
  have h := coord_tg
  unfold coreZ
  fun_prop

theorem family_tg (f : Family) (p : ℕ) :
    Function.HasTemperateGrowth (fun X : Boson 2 => familyOperator K f p (trialCoordinates X)) := by
  have hc := coord_tg
  have hZ := Z_tg K
  have hS := S_tg
  have hY : Function.HasTemperateGrowth (fun X : Boson 2 => coreY K (trialCoordinates X)) := by
    unfold coreY
    fun_prop
  cases f with
  | S =>
    simp only [familyOperator, mul_one]
    fun_prop
  | Phi =>
    have hB : Function.HasTemperateGrowth (fun X : Boson 2 => colorSquare K (trialCoordinates X)) := by
      unfold colorSquare colorEntry
      fun_prop
    have hP : Function.HasTemperateGrowth (fun X : Boson 2 => phiOperator K (trialCoordinates X)) := by
      unfold phiOperator phiNumerator
      fun_prop
    simp only [familyOperator]
    fun_prop
  | H3 =>
    have hT := tensor_tg
    have hH : Function.HasTemperateGrowth (fun X : Boson 2 => h3Operator K (trialCoordinates X)) := by
      unfold h3Operator h3Contraction
      fun_prop
    simp only [familyOperator]
    fun_prop

end Ops

theorem core_tg (M : AlgebraData 2) (v : Fermion 2) (f : Family) (p : ℕ) :
    Function.HasTemperateGrowth (originalTrialCore M v f p) := by
  have h := family_tg (fun a i => (originalTrialK M a i).restrictScalars ℝ) f p
  have hv := (ContinuousLinearMap.apply ℝ (Fermion 2) v).hasTemperateGrowth
  exact hv.comp h

/-! ### Sections -/

/-- The rows of a section. -/
def rowsAt (l : ℕ × ℕ) : List Row := rows.filter fun ρ => decide ((ρ.width.val, ρ.degree) = l)

/-- The row polynomial in the literal coordinates. -/
def rowP (M : AlgebraData 2) (v : Fermion 2) (ρ : Row) : Boson 2 → Fermion 2 :=
  rowPolynomial (invariantS ∘ trialCoordinates) (invariantU ∘ trialCoordinates)
    (originalTrialCore M v) ρ

/-- The literal section polynomial `P_l = Σ_{ρ ∈ l} c_ρ · row_ρ`. -/
def sec (M : AlgebraData 2) (v : Fermion 2) (l : ℕ × ℕ) (X : Boson 2) : Fermion 2 :=
  ((rowsAt l).map fun ρ => (ρ.coefficient : ℝ) • rowP M v ρ X).sum

theorem rowP_growth (M : AlgebraData 2) (v : Fermion 2) (ρ : Row) :
    (rowP M v ρ).HasTemperateGrowth := by
  have hc := core_tg M v ρ.family ρ.power
  have hS := S_tg
  have hU := U_tg
  change Function.HasTemperateGrowth fun X : Boson 2 =>
    (invariantS (trialCoordinates X) ^ ρ.sPower * invariantU (trialCoordinates X) ^ ρ.uPower) •
      originalTrialCore M v ρ.family ρ.power X
  fun_prop

theorem list_growth {E V I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (L : List I) (f : I → E → V) (h : ∀ i, (f i).HasTemperateGrowth) :
    Function.HasTemperateGrowth fun x => (L.map fun i => f i x).sum := by
  induction L with
  | nil => exact Function.HasTemperateGrowth.const 0
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i).add ih

theorem sec_growth (M : AlgebraData 2) (v : Fermion 2) (l : ℕ × ℕ) :
    (sec M v l).HasTemperateGrowth :=
  list_growth _ _ fun ρ => (Function.HasTemperateGrowth.const (ρ.coefficient : ℝ)).smul
    (rowP_growth M v ρ)

theorem rowP_hom (M : AlgebraData 2) (v : Fermion 2) (ρ : Row) (t : ℝ) (X : Boson 2) :
    rowP M v ρ (t • X) = t ^ ρ.polynomialDegree • rowP M v ρ X := by
  simp only [rowP, rowPolynomial, Function.comp_apply, trialCoordinates_smul, invariantS_smul,
    invariantU_smul, originalTrialCore_smul, mul_pow, smul_smul, Row.polynomialDegree, pow_add,
    pow_mul]
  refine congrArg (· • originalTrialCore M v ρ.family ρ.power X) ?_
  ring

theorem list_smul {V I : Type*} [AddCommGroup V] [Module ℝ V] (L : List I) (r : ℝ) (f : I → V) :
    r • (L.map f).sum = (L.map fun i => r • f i).sum := by
  induction L with
  | nil => simp
  | cons i L ih => simp only [List.map_cons, List.sum_cons, smul_add, ih]

/-- `P_l` is homogeneous of degree `l.2`. -/
theorem sec_hom (M : AlgebraData 2) (v : Fermion 2) (l : ℕ × ℕ) (t : ℝ) (X : Boson 2) :
    sec M v l (t • X) = t ^ l.2 • sec M v l X := by
  rw [sec, sec, list_smul]
  refine congrArg List.sum (List.map_congr_left fun ρ hρ => ?_)
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hρ
  have h3 : ρ.polynomialDegree = l.2 := by
    rw [← (rows_valid.2 ρ h1).2.1, ← of_decide_eq_true h2]
  rw [rowP_hom, h3, smul_comm]

/-! ### The averaged Gaussian profile is even -/

open FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52ProfileSchwartz in
theorem profile_even {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (x : Boson 2) :
    profileSchwartz hb hba (-x) = profileSchwartz hb hba x := by
  rw [profileSchwartz_apply, profileSchwartz_apply, averaged, averaged]
  refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
  have h : profile a b n (-x) = profile a b n x := by
    have hx (p : SpaceIndex × ColorIndex 2) : (-x) p = -x p := rfl
    simp only [profile, hx, neg_sq, mul_neg, Finset.sum_neg_distrib]
  simp only [h]

end

#print axioms sec_growth
#print axioms sec_hom
#print axioms profile_even

end FCP.ReducedTrial
