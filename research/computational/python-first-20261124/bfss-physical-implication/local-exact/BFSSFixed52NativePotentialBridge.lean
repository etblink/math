import BFSSFixed52PotentialBridge
import BFSSFixed52NativeYukawa

/-! FIXED52 native potential bridge (owner option B).

For the paired `SU(2)` data and any seed `v`, the potential part of the native H identity
(`native_charge_ibp`) for `ψ = originalGaussianTrial pairedAlgebraData v`,

  `∫ (un ‖ψ‖² + Re ⟪ψ, (1/√2) Zn ψ⟫_ℂ)`,

equals `N · potLoc`, given the O5 mass and O5 y identities (one common `N`) for the native cores
`originalTrialCore pairedAlgebraData v` and the native Yukawa operator
`Yn x = (1/√2) coreZ (originalTrialK) (trialCoordinates x)`.

It combines `potential_bridge`, `native_u` (`eval uP = invariantU`), `un_paired`
(`un = invariantU`) and `Zn_paired` (`Zn = coreZ (originalTrialK)`). The O5 identities are the
only premises. Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 400000

namespace FCP.BFSSFixed52NativePotentialBridge

open MeasureTheory MvPolynomial
open scoped InnerProductSpace
open FCP.BFSSFixed52MassBridge FCP.BFSSFixed52PotentialBridge FCP.BFSSFixed52TrialContribs

noncomputable section

local notation "MPd" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData

/-- The native Yukawa operator at the trial coordinates, as a real-linear map. -/
def Yn (x : FCP.BFSSFixed52GaussianVolume.Boson) :
    OAI.BFSSQuantum.Fermion 2 →ₗ[ℝ] OAI.BFSSQuantum.Fermion 2 :=
  (((((1 / Real.sqrt 2 : ℝ) : ℂ) • FCP.BFSSFixed52.coreZ (FCP.BFSSFixed52.originalTrialK MPd)
    (FCP.BFSSFixed52.trialCoordinates x)) : OAI.BFSSQuantum.Fermion 2 →L[ℂ]
      OAI.BFSSQuantum.Fermion 2) : OAI.BFSSQuantum.Fermion 2 →ₗ[ℂ] OAI.BFSSQuantum.Fermion 2).restrictScalars ℝ

/-- On `EuclideanSpace ℂ ι` the real inner product (from `PiLp`) is the real part of the complex
one. -/
theorem real_inner_euclidean {ι : Type} [Fintype ι] (p q : EuclideanSpace ℂ ι) :
    inner ℝ p q = RCLike.re ⟪p, q⟫_ℂ := by
  simp only [PiLp.inner_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => rfl

theorem re_inner_Yn (x : FCP.BFSSFixed52GaussianVolume.Boson) (p : OAI.BFSSQuantum.Fermion 2) :
    RCLike.re ⟪p, ((1 / Real.sqrt 2 : ℝ) : ℂ) • FCP.BFSSFixed52.coreZ
        (FCP.BFSSFixed52.originalTrialK MPd) (FCP.BFSSFixed52.trialCoordinates x) p⟫_ℂ =
      inner ℝ p (Yn x p) := by
  rw [real_inner_euclidean]
  rfl

/-- The native trial invariants. -/
abbrev Sn : FCP.BFSSFixed52GaussianVolume.Boson → ℝ :=
  FCP.BFSSFixed52.invariantS ∘ FCP.BFSSFixed52.trialCoordinates

abbrev Un : FCP.BFSSFixed52GaussianVolume.Boson → ℝ :=
  FCP.BFSSFixed52.invariantU ∘ FCP.BFSSFixed52.trialCoordinates

set_option maxHeartbeats 1000000 in
/-- **Native potential bridge.** O5 mass and O5 y for the native paired cores give the potential
part of the native H identity as `N · potLoc`. -/
theorem native_potential_bridge (v : OAI.BFSSQuantum.Fermion 2) (N : ℝ)
    (hmass : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPair Sn Un (FCP.BFSSFixed52.originalTrialCore MPd v) l r x = N * massPoly l r x)
    (hy : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPairY Sn Un (FCP.BFSSFixed52.originalTrialCore MPd v) Yn l r x = N * famPoly yPair l r x) :
    (∫ X : OAI.BFSSQuantum.Boson 2,
        (FCP.BFSSFixed52NativeClifford.un MPd X *
            ‖FCP.BFSSFixed52.originalGaussianTrial MPd v X‖ ^ 2 +
          RCLike.re ⟪FCP.BFSSFixed52.originalGaussianTrial MPd v X,
            ((1 / Real.sqrt 2 : ℝ) : ℂ) • FCP.BFSSFixed52NativeClifford.Zn MPd X
              (FCP.BFSSFixed52.originalGaussianTrial MPd v X)⟫_ℂ)) =
      N * potLoc := by
  rw [← potential_bridge Sn Un (FCP.BFSSFixed52.originalTrialCore MPd v) Yn N hmass hy]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  have hu : FCP.BFSSFixed52NativeClifford.un MPd X = eval X.ofLp FCP.BFSSFixed52GramInvariants.uP := by
    rw [native_u]
    exact FCP.BFSSFixed52NativePotential.un_paired X
  have hz : FCP.BFSSFixed52NativeClifford.Zn MPd X =
      FCP.BFSSFixed52.coreZ (FCP.BFSSFixed52.originalTrialK MPd) (FCP.BFSSFixed52.trialCoordinates X) :=
    FCP.BFSSFixed52NativeYukawa.Zn_paired X
  have hψ : FCP.BFSSFixed52.originalGaussianTrial MPd v X =
      FCP.BFSSFixed52.trial Sn Un (FCP.BFSSFixed52.originalTrialCore MPd v)
        FCP.BFSSFixed52.gaussianProfile X := rfl
  simp only
  rw [hu, hz, hψ]
  rw [add_right_inj]
  exact re_inner_Yn X _

end

#print axioms native_potential_bridge

end FCP.BFSSFixed52NativePotentialBridge
