import BFSSFixed52ProfileSchwartz
import BFSSFixed52NativeHBridge

/-! FIXED52 trial regularity, part 3: the native 52-row trial is a Schwartz function, and the
native charge identity therefore applies to it.

* `row_temperate`: native row polynomials have temperate growth (any `AlgebraData 2`, any seed);
* `trialSchwartz M v : 𝓢(Boson 2, Fermion 2)` with `trialSchwartz_apply`:
  `trialSchwartz M v X = originalGaussianTrial M v X`;
* **`native_charge_H`**: for `pairedAlgebraData`, under O5 mass, y, τ and ν (one common `N`),
  `(1/16) Σ_α ∫ ‖Q_α ψ‖² = N · HLoc`, with `Q_α` the literal native charge
  (`native_charge_ibp`).

Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 400000

namespace FCP.BFSSFixed52NativeTrialSchwartz

open MeasureTheory MvPolynomial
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

theorem row_tg (M : AlgebraData 2) (v : Fermion 2) (ρ : FCP.BFSSFixed52MassBridge.NRow) :
    Function.HasTemperateGrowth (FCP.BFSSFixed52.rowPolynomial
      (fun X : Boson 2 => invariantS (trialCoordinates X))
      (fun X : Boson 2 => invariantU (trialCoordinates X)) (originalTrialCore M v) ρ) := by
  unfold FCP.BFSSFixed52.rowPolynomial
  have hc := core_tg M v ρ.family ρ.power
  have hS := S_tg
  have hU := U_tg
  fun_prop

theorem widths_ok (j : Fin 2) :
    (0 : ℝ) < ((FCP.BFSSFixed52.widths j).2 : ℝ) ∧
      ((FCP.BFSSFixed52.widths j).2 : ℝ) ≤ (FCP.BFSSFixed52.widths j).1 := by
  fin_cases j <;> norm_num [FCP.BFSSFixed52.widths]

/-- One row of the trial as a Schwartz function. -/
def rowSchwartz (M : AlgebraData 2) (v : Fermion 2) (ρ : FCP.BFSSFixed52MassBridge.NRow) :
    𝓢(Boson 2, Fermion 2) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Fermion 2 →L[ℝ] Fermion 2)
    (row_tg M v ρ)
    ((ρ.coefficient : ℝ) • FCP.BFSSFixed52ProfileSchwartz.profileSchwartz (widths_ok ρ.width).1
      (widths_ok ρ.width).2)

/-- **The native trial as a Schwartz function.** -/
def trialSchwartz (M : AlgebraData 2) (v : Fermion 2) : 𝓢(Boson 2, Fermion 2) :=
  (FCP.BFSSFixed52.rows.map fun ρ => rowSchwartz M v ρ).sum

theorem schwartz_list_sum_apply {ι : Type*} (L : List ι) (f : ι → 𝓢(Boson 2, Fermion 2)) (X : Boson 2) :
    (L.map f).sum X = (L.map fun i => f i X).sum := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [List.map_cons, List.sum_cons, add_apply, ih]

theorem trialSchwartz_apply (M : AlgebraData 2) (v : Fermion 2) (X : Boson 2) :
    trialSchwartz M v X = originalGaussianTrial M v X := by
  rw [trialSchwartz, schwartz_list_sum_apply]
  refine congrArg List.sum (List.map_congr_left fun ρ _ => ?_)
  rw [rowSchwartz, SchwartzMap.bilinLeftCLM_apply]
  simp only [ContinuousLinearMap.lsmul_apply, smul_apply, smul_eq_mul]
  rfl

theorem trialSchwartz_coe (M : AlgebraData 2) (v : Fermion 2) :
    (trialSchwartz M v : Boson 2 → Fermion 2) = originalGaussianTrial M v :=
  funext (trialSchwartz_apply M v)

local notation "MPd" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData

open FCP.BFSSFixed52MassBridge FCP.BFSSFixed52PotentialBridge FCP.BFSSFixed52HSplit
open FCP.BFSSFixed52KineticExpand FCP.BFSSFixed52KineticBridge FCP.BFSSFixed52NativePotentialBridge in
set_option maxHeartbeats 2000000 in
/-- **Native charge H identity.** The literal native charge of the paired trial satisfies
`(1/16) Σ_α ∫ ‖Q_α ψ‖² = N · HLoc` under the four O5 identities. -/
theorem native_charge_H (v : Fermion 2) (N : ℝ)
    (hmass : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPair Sn Un (originalTrialCore MPd v) l r x = N * massPoly l r x)
    (hy : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPairY Sn Un (originalTrialCore MPd v) Yn l r x = N * famPoly yPair l r x)
    (htau : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      tauR Sn Un (originalTrialCore MPd v) l r x = N * rowsScal (tauRows l r) x)
    (hnu : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x, ∀ j k,
      (nuMat Sn Un (originalTrialCore MPd v) l r x j k +
        nuMat Sn Un (originalTrialCore MPd v) l r x k j) / 2 = N * rowsMat (nuRows l r) x j k) :
    (1 / 16 : ℝ) * ∑ α : SpinIndex, ∫ x : Boson 2,
        ‖(∑ i : SpaceIndex, ∑ A : ColorIndex 2, ∑ b : SpinIndex,
          (-Complex.I * (AlgebraData.gamma MPd i α b : ℂ)) •
            AlgebraData.theta MPd b A (FCP.BFSSFixed52ChargeIBP.dpart (i, A) (trialSchwartz MPd v) x)) +
          FCP.BFSSMOLL2G0.potentialOperator MPd α x (trialSchwartz MPd v x)‖ ^ 2 =
      N * FCP.BFSSFixed52TrialContribs.HLoc := by
  rw [FCP.BFSSFixed52NativeClifford.native_charge_ibp MPd (trialSchwartz MPd v),
    ← FCP.BFSSFixed52NativeHBridge.native_H_bridge v N hmass hy htau hnu]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  simp only [FCP.BFSSFixed52ChargeIBP.dpart_apply, trialSchwartz_coe, trialSchwartz_apply]
  rfl

end

#print axioms trialSchwartz_apply
#print axioms native_charge_H

end FCP.BFSSFixed52NativeTrialSchwartz
