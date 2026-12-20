import BFSSFixed52NativeTrialSchwartz
import BFSSFixed52ACorr
import BFSSFixed52NativeAOps
import BFSSFixed52ChargeIBPWeightS

/-! FIXED52 native A bridge, part 1 (owner option B).

Proved here (local replay): the two native-form bridges `native_commonS_bridge` (s-weighted H part,
`= N · commonS`) and `native_corr_bridge` (weight corrections with the native `Btn`, `CVn`,
`= N · corrLoc`), stated for `originalGaussianTrial pairedAlgebraData v`.

NOT proved here: the final assembly `native_charge_A` (identifying the output of `charge_ibp_s`
for `trialSchwartz` with these two integrals). The description below states the intended
assembly; local elaboration of it exceeded the session's memory (> 11.8 GB), see the memo
FIXED52_A_SPLIT_CORRECTIONS_AND_BETA_CHECK_2026_12_20.md.

Original description of the intended assembly:

With `ψ = trialSchwartz pairedAlgebraData v`, the literal native charge weighted by `‖x‖² = s`
satisfies

  `(1/16) Σ_α ∫ ‖x‖² ‖Q_α ψ‖² = N · auxLoc`   (`native_charge_A`)

under seven O5 identities with one common `N`: mass, y, τ, ν (the H hypotheses) and t, β, v for
the native correction operators `Btn` and `CVn` (`BFSSFixed52NativeAOps`). The proof combines
`charge_ibp_s` (the weighted identity at `W = ‖x‖²`), `commonS_bridge` and `corr_bridge` with
`auxLoc_split`. Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 400000

namespace FCP.BFSSFixed52NativeABridge

open MeasureTheory MvPolynomial
open scoped InnerProductSpace SchwartzMap
open FCP.BFSSFixed52 OAI.BFSSQuantum

noncomputable section

local notation "MPd" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData

open FCP.BFSSFixed52MassBridge FCP.BFSSFixed52PotentialBridge FCP.BFSSFixed52HSplit
open FCP.BFSSFixed52KineticExpand FCP.BFSSFixed52KineticBridge FCP.BFSSFixed52NativePotentialBridge
open FCP.BFSSFixed52ASplit FCP.BFSSFixed52ACommon FCP.BFSSFixed52CorrExpand FCP.BFSSFixed52ACorr
open FCP.BFSSFixed52GradientKernels FCP.BFSSFixed52NativeAOps FCP.BFSSFixed52WeightAlgebra
open FCP.BFSSFixed52NativeTrialSchwartz

theorem normsq_eq_s (X : Boson 2) :
    ‖X‖ ^ 2 = eval X.ofLp FCP.BFSSFixed52GramInvariants.sP := by
  rw [native_s, PiLp.norm_sq_eq_of_L2]
  simp only [invariantS, trialCoordinates, Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]
  rfl

theorem trial_apply (v : Fermion 2) (X : Boson 2) : trialSchwartz MPd v X =
    FCP.BFSSFixed52.trial Sn Un (originalTrialCore MPd v) FCP.BFSSFixed52.gaussianProfile X :=
  trialSchwartz_apply MPd v X

theorem trial_dpart (v : Fermion 2) (X : Boson 2) (e : SpaceIndex × ColorIndex 2) :
    FCP.BFSSFixed52ChargeIBP.dpart e (trialSchwartz MPd v) X =
      fderiv ℝ (FCP.BFSSFixed52.trial Sn Un (originalTrialCore MPd v)
        FCP.BFSSFixed52.gaussianProfile) X (ed e) := by
  rw [FCP.BFSSFixed52ChargeIBP.dpart_apply, trialSchwartz_coe]
  rfl

/-- The `s`-weighted H part, in the native `originalGaussianTrial` form. -/
theorem native_commonS_bridge (v : Fermion 2) (N : ℝ)
    (hmass : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPair Sn Un (originalTrialCore MPd v) l r x = N * massPoly l r x)
    (hy : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPairY Sn Un (originalTrialCore MPd v) Yn l r x = N * famPoly yPair l r x)
    (htau : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      tauR Sn Un (originalTrialCore MPd v) l r x = N * rowsScal (tauRows l r) x)
    (hnu : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x, ∀ j k,
      (nuMat Sn Un (originalTrialCore MPd v) l r x j k +
        nuMat Sn Un (originalTrialCore MPd v) l r x k j) / 2 = N * rowsMat (nuRows l r) x j k) :
    (∫ X : Boson 2, eval X.ofLp FCP.BFSSFixed52GramInvariants.sP *
        ((1 / 2 : ℝ) * ∑ d : FCP.BFSSFixed52GaussianVolume.Index,
          ‖fderiv ℝ (originalGaussianTrial MPd v) X (ed d)‖ ^ 2 +
        FCP.BFSSFixed52NativeClifford.un MPd X * ‖originalGaussianTrial MPd v X‖ ^ 2 +
        RCLike.re ⟪originalGaussianTrial MPd v X,
          ((1 / Real.sqrt 2 : ℝ) : ℂ) • FCP.BFSSFixed52NativeClifford.Zn MPd X
            (originalGaussianTrial MPd v X)⟫_ℂ)) =
      N * commonS := by
  obtain ⟨-, hc⟩ := commonS_bridge Sn Un (originalTrialCore MPd v)
    (FCP.BFSSFixed52NativeHBridge.row_diff MPd v) Yn N hmass hy htau hnu
  rw [← hc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  have hu : FCP.BFSSFixed52NativeClifford.un MPd X =
      eval X.ofLp FCP.BFSSFixed52GramInvariants.uP := by
    rw [native_u]
    exact FCP.BFSSFixed52NativePotential.un_paired X
  have hz : FCP.BFSSFixed52NativeClifford.Zn MPd X =
      coreZ (originalTrialK MPd) (trialCoordinates X) :=
    FCP.BFSSFixed52NativeYukawa.Zn_paired X
  have hψ : originalGaussianTrial MPd v =
      FCP.BFSSFixed52.trial Sn Un (originalTrialCore MPd v) FCP.BFSSFixed52.gaussianProfile := rfl
  simp only
  rw [hu, hz, hψ]
  refine congrArg₂ (· * ·) (by with_reducible_and_instances rfl) ?_
  rw [add_right_inj]
  exact re_inner_Yn X _

/-- The weight corrections, in the native `originalGaussianTrial` form. -/
theorem native_corr_bridge (v : Fermion 2) (N : ℝ)
    (ht : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x, ∀ j k,
      (nuOf x (fun i j => tR Sn Un (originalTrialCore MPd v) Btn l r x (i, j)) j k +
        nuOf x (fun i j => tR Sn Un (originalTrialCore MPd v) Btn l r x (i, j)) k j) / 2 =
        2 * N * rowsMat (tRows l r) x j k)
    (hb : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      betaR Sn Un (originalTrialCore MPd v) Btn l r x = 2 * N * rowsScal (betaRows l r) x)
    (hv : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPairY Sn Un (originalTrialCore MPd v) CVn l r x = Real.sqrt 2 * N * rowsScal (vRows l r) x) :
    (∫ X : Boson 2, (-1 / 16 : ℝ) * ∑ d : FCP.BFSSFixed52GaussianVolume.Index,
        inner ℝ (originalGaussianTrial MPd v X)
          (Btn X d (fderiv ℝ (originalGaussianTrial MPd v) X (ed d))) +
      (-1 / (8 * Real.sqrt 2) : ℝ) *
        inner ℝ (originalGaussianTrial MPd v X) (CVn X (originalGaussianTrial MPd v X))) =
      N * corrLoc := by
  obtain ⟨-, hc⟩ := corr_bridge Sn Un (originalTrialCore MPd v) Btn CVn
    (FCP.BFSSFixed52NativeHBridge.row_diff MPd v) N ht hb hv
  rw [← hc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  have hψ : originalGaussianTrial MPd v =
      FCP.BFSSFixed52.trial Sn Un (originalTrialCore MPd v) FCP.BFSSFixed52.gaussianProfile := rfl
  simp only
  rw [hψ]

end

#print axioms normsq_eq_s
#print axioms native_commonS_bridge
#print axioms native_corr_bridge

end FCP.BFSSFixed52NativeABridge
