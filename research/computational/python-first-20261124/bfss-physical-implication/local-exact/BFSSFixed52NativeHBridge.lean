import BFSSFixed52HBridge
import BFSSFixed52NativePotentialBridge

/-! FIXED52 native H bridge (owner option B).

* `family_diff`, `core_diff`, `row_diff`: the native family operators, cores
  `originalTrialCore M v f p` and row polynomials are differentiable (they are polynomial in the
  coordinates; proved for any `AlgebraData 2` and seed);
* `native_H_bridge`: for `pairedAlgebraData` and any seed `v`, with
  `ψ = originalGaussianTrial pairedAlgebraData v`, the right side of `native_charge_ibp`,

    `∫ (½ Σ_d ‖∂_d ψ‖² + un ‖ψ‖² + Re ⟪ψ, (1/√2) Zn ψ⟫_ℂ)`,

  equals `N · HLoc`, given the O5 mass, y, τ and ν identities (one common `N`) for the native
  paired cores and `Yn`.

The O5 identities are the only premises. Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 400000

namespace FCP.BFSSFixed52NativeHBridge

open MeasureTheory MvPolynomial
open scoped InnerProductSpace
open FCP.BFSSFixed52 OAI.BFSSQuantum
open private colorSymmetricCube traceInsertion swapTensor in FCP.BFSSFixed52.orderedH3Tensor
open private colorSquare phiNumerator in FCP.BFSSFixed52.phiOperator
open private h3Contraction in FCP.BFSSFixed52.h3Operator
open private gram in FCP.BFSSFixed52.invariantU

noncomputable section

theorem coord_diff (i : SpaceIndex) (a : TrialColor) :
    Differentiable ℝ (fun X : Boson 2 => trialCoordinates X i a) := by
  unfold trialCoordinates
  fun_prop

theorem tensor_diff (a b c : TrialColor) (p : SpaceIndex × SpaceIndex × SpaceIndex) :
    Differentiable ℝ (fun X : Boson 2 => orderedH3Tensor (trialCoordinates X) a b c p) := by
  unfold orderedH3Tensor swapTensor traceInsertion colorSymmetricCube trialCoordinates
  fun_prop

theorem S_diff : Differentiable ℝ (fun X : Boson 2 => invariantS (trialCoordinates X)) := by
  unfold invariantS trialCoordinates
  fun_prop

theorem U_diff : Differentiable ℝ (fun X : Boson 2 => invariantU (trialCoordinates X)) := by
  unfold invariantU gram trialCoordinates
  fun_prop

section Ops

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (K : TrialColor → SpaceIndex → A)

theorem Z_diff : Differentiable ℝ (fun X : Boson 2 => coreZ K (trialCoordinates X)) := by
  unfold coreZ
  exact Differentiable.fun_sum fun a _ => Differentiable.fun_sum fun i _ =>
    (coord_diff i a).smul_const _

theorem E_diff (d c : TrialColor) :
    Differentiable ℝ (fun X : Boson 2 => colorEntry K (trialCoordinates X) d c) := by
  unfold colorEntry
  exact Differentiable.fun_sum fun i _ => (coord_diff i d).smul_const _

theorem family_diff (f : Family) (p : ℕ) :
    Differentiable ℝ (fun X : Boson 2 => familyOperator K f p (trialCoordinates X)) := by
  have hZ := Z_diff K
  have hS := S_diff
  have hY : Differentiable ℝ (fun X : Boson 2 => coreY K (trialCoordinates X)) := by
    unfold coreY
    fun_prop
  cases f with
  | S =>
    simp only [familyOperator, mul_one]
    fun_prop
  | Phi =>
    have hE := E_diff K
    have hB : Differentiable ℝ (fun X : Boson 2 => colorSquare K (trialCoordinates X)) := by
      unfold colorSquare
      fun_prop
    have hP : Differentiable ℝ (fun X : Boson 2 => phiOperator K (trialCoordinates X)) := by
      unfold phiOperator phiNumerator
      fun_prop
    simp only [familyOperator]
    fun_prop
  | H3 =>
    have hT := tensor_diff
    have hH : Differentiable ℝ (fun X : Boson 2 => h3Operator K (trialCoordinates X)) := by
      unfold h3Operator h3Contraction
      fun_prop
    simp only [familyOperator]
    fun_prop

end Ops

theorem core_diff (M : AlgebraData 2) (v : Fermion 2) (f : Family) (p : ℕ) :
    Differentiable ℝ (originalTrialCore M v f p) := by
  have h := family_diff (fun a i => (originalTrialK M a i).restrictScalars ℝ) f p
  exact h.clm_apply (differentiable_const v)

theorem row_diff (M : AlgebraData 2) (v : Fermion 2) (ρ : FCP.BFSSFixed52MassBridge.NRow) :
    Differentiable ℝ (FCP.BFSSFixed52.rowPolynomial FCP.BFSSFixed52NativePotentialBridge.Sn
      FCP.BFSSFixed52NativePotentialBridge.Un (originalTrialCore M v) ρ) := by
  unfold FCP.BFSSFixed52.rowPolynomial
  have hc := core_diff M v ρ.family ρ.power
  have hS := S_diff
  have hU := U_diff
  simp only [FCP.BFSSFixed52NativePotentialBridge.Sn, FCP.BFSSFixed52NativePotentialBridge.Un,
    Function.comp_def]
  fun_prop

local notation "MPd" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData

open FCP.BFSSFixed52MassBridge FCP.BFSSFixed52PotentialBridge FCP.BFSSFixed52HSplit
open FCP.BFSSFixed52KineticExpand FCP.BFSSFixed52KineticBridge FCP.BFSSFixed52NativePotentialBridge in
set_option maxHeartbeats 1000000 in
/-- **Native H bridge.** -/
theorem native_H_bridge (v : Fermion 2) (N : ℝ)
    (hmass : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPair Sn Un (originalTrialCore MPd v) l r x = N * massPoly l r x)
    (hy : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPairY Sn Un (originalTrialCore MPd v) Yn l r x = N * famPoly yPair l r x)
    (htau : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      tauR Sn Un (originalTrialCore MPd v) l r x = N * rowsScal (tauRows l r) x)
    (hnu : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x, ∀ j k,
      (nuMat Sn Un (originalTrialCore MPd v) l r x j k +
        nuMat Sn Un (originalTrialCore MPd v) l r x k j) / 2 = N * rowsMat (nuRows l r) x j k) :
    (∫ X : Boson 2, ((1 / 2 : ℝ) * ∑ d : FCP.BFSSFixed52GaussianVolume.Index,
          ‖fderiv ℝ (originalGaussianTrial MPd v) X (ed d)‖ ^ 2 +
        FCP.BFSSFixed52NativeClifford.un MPd X * ‖originalGaussianTrial MPd v X‖ ^ 2 +
        RCLike.re ⟪originalGaussianTrial MPd v X,
          ((1 / Real.sqrt 2 : ℝ) : ℂ) • FCP.BFSSFixed52NativeClifford.Zn MPd X
            (originalGaussianTrial MPd v X)⟫_ℂ)) =
      N * FCP.BFSSFixed52TrialContribs.HLoc := by
  rw [← FCP.BFSSFixed52HBridge.H_bridge Sn Un (originalTrialCore MPd v) (row_diff MPd v) Yn N
    hmass hy htau hnu]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  have hu : FCP.BFSSFixed52NativeClifford.un MPd X = eval X.ofLp FCP.BFSSFixed52GramInvariants.uP := by
    rw [native_u]
    exact FCP.BFSSFixed52NativePotential.un_paired X
  have hz : FCP.BFSSFixed52NativeClifford.Zn MPd X =
      coreZ (originalTrialK MPd) (trialCoordinates X) :=
    FCP.BFSSFixed52NativeYukawa.Zn_paired X
  have hψ : originalGaussianTrial MPd v =
      FCP.BFSSFixed52.trial Sn Un (originalTrialCore MPd v) FCP.BFSSFixed52.gaussianProfile := rfl
  simp only
  rw [hu, hz, hψ, add_right_inj]
  exact re_inner_Yn X _

#print axioms core_diff
#print axioms native_H_bridge

end

end FCP.BFSSFixed52NativeHBridge
