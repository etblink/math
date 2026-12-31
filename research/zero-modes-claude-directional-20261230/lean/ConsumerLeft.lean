import ConsumerNTV
import BetaRight

/-! LOCAL CANDIDATE, not qualified. What the original O5 consumer still needs.

`native_commonS_bridge` and `native_corr_bridge` have seven families of premises. Mass, Yukawa, `ν`, `t` and `v` are discharged for all 256 ordered
pairs with the same factor `N = 1`. **`commonS_of_tau`** and **`corr_of_beta`** keep the `τ` and the `β` premises as hypotheses; both are open for 112
ordered pairs. The integrals are not evaluated here, and nothing is said about their sign. -/

namespace FCP.ConsumerLeft
open MeasureTheory MvPolynomial OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ConsumerBridge FCP.DirTables
open FCP.BFSSFixed52MassBridge FCP.BFSSFixed52PotentialBridge FCP.BFSSFixed52HSplit
open FCP.BFSSFixed52KineticExpand FCP.BFSSFixed52KineticBridge FCP.BFSSFixed52NativePotentialBridge
open FCP.BFSSFixed52ASplit FCP.BFSSFixed52ACommon FCP.BFSSFixed52CorrExpand FCP.BFSSFixed52ACorr
open FCP.BFSSFixed52NativeAOps FCP.BFSSFixed52NativeABridge
open scoped InnerProductSpace

local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData

/-- The `s`-weighted part of the energy, from the `τ` premises alone. -/
theorem commonS_of_tau (htau : ∀ l ∈ secs, ∀ r ∈ secs, ∀ x, tauR Sn Un (originalTrialCore MP s₀) l r x = 1 * rowsScal (tauRows l r) x) :
    (∫ X : Boson 2, eval X.ofLp FCP.BFSSFixed52GramInvariants.sP *
        ((1 / 2 : ℝ) * ∑ d : FCP.BFSSFixed52GaussianVolume.Index, ‖fderiv ℝ (originalGaussianTrial MP s₀) X (ed d)‖ ^ 2 +
        FCP.BFSSFixed52NativeClifford.un MP X * ‖originalGaussianTrial MP s₀ X‖ ^ 2 +
        RCLike.re ⟪originalGaussianTrial MP s₀ X, ((1 / Real.sqrt 2 : ℝ) : ℂ) • FCP.BFSSFixed52NativeClifford.Zn MP X (originalGaussianTrial MP s₀ X)⟫_ℂ)) = 1 * commonS :=
  native_commonS_bridge s₀ 1 (fun _ hl _ hr x => FCP.MixedRecords.O5_mass_all hl hr x) (fun _ hl _ hr x => FCP.MixedRecords.O5_y_all hl hr x) htau (fun _ hl _ hr x j k => O5_nu_all hl hr x j k)
/-- The weight corrections, from the `β` premises alone. -/
theorem corr_of_beta (hb : ∀ l ∈ secs, ∀ r ∈ secs, ∀ x, betaR Sn Un (originalTrialCore MP s₀) Btn l r x = 2 * 1 * rowsScal (betaRows l r) x) :
    (∫ X : Boson 2, (-1 / 16 : ℝ) * ∑ d : FCP.BFSSFixed52GaussianVolume.Index,
        inner ℝ (originalGaussianTrial MP s₀ X) (Btn X d (fderiv ℝ (originalGaussianTrial MP s₀) X (ed d))) +
      (-1 / (8 * Real.sqrt 2) : ℝ) * inner ℝ (originalGaussianTrial MP s₀ X) (CVn X (originalGaussianTrial MP s₀ X))) = 1 * corrLoc :=
  native_corr_bridge s₀ 1 (fun _ hl _ hr x j k => O5_t_all hl hr x j k) hb (fun _ hl _ hr x => O5_v_all hl hr x)

#print axioms commonS_of_tau
#print axioms corr_of_beta
end FCP.ConsumerLeft
