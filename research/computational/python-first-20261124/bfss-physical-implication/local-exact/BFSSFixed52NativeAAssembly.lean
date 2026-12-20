import BFSSFixed52NativeABridge

/-! FIXED52 native A assembly (owner option B): `native_charge_A`, assembled from separately
compiled lemmas (weighted identity for the trial, common and correction pointwise
identifications, their integrals). Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 400000

namespace FCP.BFSSFixed52NativeAAssembly

open MeasureTheory MvPolynomial
open scoped InnerProductSpace SchwartzMap
open FCP.BFSSFixed52 OAI.BFSSQuantum

noncomputable section

local notation "MPd" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData

open FCP.BFSSFixed52MassBridge FCP.BFSSFixed52PotentialBridge FCP.BFSSFixed52HSplit
open FCP.BFSSFixed52KineticExpand FCP.BFSSFixed52KineticBridge FCP.BFSSFixed52NativePotentialBridge
open FCP.BFSSFixed52ASplit FCP.BFSSFixed52ACommon FCP.BFSSFixed52CorrExpand FCP.BFSSFixed52ACorr
open FCP.BFSSFixed52GradientKernels FCP.BFSSFixed52NativeAOps FCP.BFSSFixed52WeightAlgebra
open FCP.BFSSFixed52NativeTrialSchwartz FCP.BFSSFixed52NativeABridge

/-- The `s`-weighted H part of the native weighted identity equals `N · commonS`. -/
theorem common_int (v : Fermion 2) (N : ℝ)
    (hmass : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPair Sn Un (originalTrialCore MPd v) l r x = N * massPoly l r x)
    (hy : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPairY Sn Un (originalTrialCore MPd v) Yn l r x = N * famPoly yPair l r x)
    (htau : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      tauR Sn Un (originalTrialCore MPd v) l r x = N * rowsScal (tauRows l r) x)
    (hnu : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x, ∀ j k,
      (nuMat Sn Un (originalTrialCore MPd v) l r x j k +
        nuMat Sn Un (originalTrialCore MPd v) l r x k j) / 2 = N * rowsMat (nuRows l r) x j k) :
    (∫ x : Boson 2, ‖x‖ ^ 2 * ((1 / 2 : ℝ) * ∑ d : SpaceIndex × ColorIndex 2,
          ‖FCP.BFSSFixed52ChargeIBP.dpart d (trialSchwartz MPd v) x‖ ^ 2 +
        FCP.BFSSFixed52NativeClifford.un MPd x * ‖trialSchwartz MPd v x‖ ^ 2 +
        RCLike.re ⟪trialSchwartz MPd v x, ((1 / Real.sqrt 2 : ℝ) : ℂ) •
          FCP.BFSSFixed52NativeClifford.Zn MPd x (trialSchwartz MPd v x)⟫_ℂ)) = N * commonS := by
  rw [← native_commonS_bridge v N hmass hy htau hnu]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  simp only [FCP.BFSSFixed52ChargeIBP.dpart_apply, trialSchwartz_coe, trialSchwartz_apply]
  rw [normsq_eq_s]
  rfl

/-- The `v` correction term, pointwise. -/
theorem corr_term_v (v : Fermion 2) (X : Boson 2) :
    inner ℝ (trialSchwartz MPd v X) (CVG MPd X (trialSchwartz MPd v X)) =
      inner ℝ (originalGaussianTrial MPd v X) (CVn X (originalGaussianTrial MPd v X)) := by
  have hψ : originalGaussianTrial MPd v =
      FCP.BFSSFixed52.trial Sn Un (originalTrialCore MPd v) FCP.BFSSFixed52.gaussianProfile := rfl
  rw [trial_apply, hψ]


/-- The `t`/`β` correction term, pointwise (function-level `originalGaussianTrial = trial`). -/
theorem corr_term_e (v : Fermion 2) (X : Boson 2) (e : SpaceIndex × ColorIndex 2) :
    inner ℝ (trialSchwartz MPd v X) (BtG MPd X e (FCP.BFSSFixed52ChargeIBP.dpart e (trialSchwartz MPd v) X)) =
      inner ℝ (originalGaussianTrial MPd v X)
        (Btn X e (fderiv ℝ (originalGaussianTrial MPd v) X (ed e))) := by
  have hψ : originalGaussianTrial MPd v =
      FCP.BFSSFixed52.trial Sn Un (originalTrialCore MPd v) FCP.BFSSFixed52.gaussianProfile := rfl
  rw [trial_apply, trial_dpart, hψ]

/-- Reindexing a sum along the alias `Index = SpaceIndex × ColorIndex 2`. -/
theorem sum_alias (f : FCP.BFSSFixed52GaussianVolume.Index → ℝ) :
    ∑ e : SpaceIndex × ColorIndex 2, f e = ∑ e : FCP.BFSSFixed52GaussianVolume.Index, f e := by
  rfl


/-- The merged weight corrections of the native weighted identity equal `N · corrLoc`. -/
theorem corr_int (v : Fermion 2) (N : ℝ)
    (ht : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x, ∀ j k,
      (nuOf x (fun i j => tR Sn Un (originalTrialCore MPd v) Btn l r x (i, j)) j k +
        nuOf x (fun i j => tR Sn Un (originalTrialCore MPd v) Btn l r x (i, j)) k j) / 2 =
        2 * N * rowsMat (tRows l r) x j k)
    (hb : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      betaR Sn Un (originalTrialCore MPd v) Btn l r x = 2 * N * rowsScal (betaRows l r) x)
    (hv : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPairY Sn Un (originalTrialCore MPd v) CVn l r x = Real.sqrt 2 * N * rowsScal (vRows l r) x) :
    (∫ x : Boson 2, FCP.BFSSFixed52ChargeIBPWeightS.corrS (trialSchwartz MPd v)
        (FCP.BFSSFixed52NativeClifford.Tn MPd) (FCP.BFSSFixed52NativeClifford.B_growth MPd) x) =
      N * corrLoc := by
  rw [integral_congr_ae (Filter.Eventually.of_forall (corrS_eq MPd (trialSchwartz MPd v))),
    ← native_corr_bridge v N ht hb hv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  refine congrArg₂ (· + ·) (congrArg ((-1 / 16 : ℝ) * ·) ?_)
    (congrArg ((-1 / (8 * Real.sqrt 2) : ℝ) * ·) (corr_term_v v X))
  exact (Finset.sum_congr rfl fun e _ => corr_term_e v X e).trans (sum_alias _)

/-- **Native charge A identity.** For the literal native charge of the paired trial
`ψ = trialSchwartz pairedAlgebraData v`, the O5 identities mass, y, τ, ν, t, β, v (one common
`N`) give `(1/16) Σ_α ∫ ‖x‖² ‖Q_α ψ‖² = N · auxLoc`. -/
theorem native_charge_A (v : Fermion 2) (N : ℝ)
    (hmass : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPair Sn Un (originalTrialCore MPd v) l r x = N * massPoly l r x)
    (hy : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPairY Sn Un (originalTrialCore MPd v) Yn l r x = N * famPoly yPair l r x)
    (htau : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      tauR Sn Un (originalTrialCore MPd v) l r x = N * rowsScal (tauRows l r) x)
    (hnu : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x, ∀ j k,
      (nuMat Sn Un (originalTrialCore MPd v) l r x j k +
        nuMat Sn Un (originalTrialCore MPd v) l r x k j) / 2 = N * rowsMat (nuRows l r) x j k)
    (ht : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x, ∀ j k,
      (nuOf x (fun i j => tR Sn Un (originalTrialCore MPd v) Btn l r x (i, j)) j k +
        nuOf x (fun i j => tR Sn Un (originalTrialCore MPd v) Btn l r x (i, j)) k j) / 2 =
        2 * N * rowsMat (tRows l r) x j k)
    (hb : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      betaR Sn Un (originalTrialCore MPd v) Btn l r x = 2 * N * rowsScal (betaRows l r) x)
    (hv : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPairY Sn Un (originalTrialCore MPd v) CVn l r x = Real.sqrt 2 * N * rowsScal (vRows l r) x) :
    (1 / 16 : ℝ) * ∑ α : SpinIndex, ∫ x : Boson 2, ‖x‖ ^ 2 *
        ‖(∑ i : SpaceIndex, ∑ A : ColorIndex 2, ∑ b : SpinIndex,
          (-Complex.I * (AlgebraData.gamma MPd i α b : ℂ)) •
            AlgebraData.theta MPd b A (FCP.BFSSFixed52ChargeIBP.dpart (i, A) (trialSchwartz MPd v) x)) +
          FCP.BFSSMOLL2G0.potentialOperator MPd α x (trialSchwartz MPd v x)‖ ^ 2 =
      N * FCP.BFSSFixed52TrialContribs.auxLoc := by
  rw [native_charge_ibp_s MPd (trialSchwartz MPd v), common_int v N hmass hy htau hnu,
    corr_int v N ht hb hv, auxLoc_split, mul_add]

end

#print axioms common_int
#print axioms corr_term_v
#print axioms corr_term_e
#print axioms sum_alias
#print axioms corr_int
#print axioms native_charge_A

end FCP.BFSSFixed52NativeAAssembly
