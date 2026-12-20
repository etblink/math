import diagnostics.Fixed52ExchangeChunks.WeightedIntegral
import BFSSFixed52NativeLiteralMargin

/-! FIXED52 literal boundary (owner option B): BT's literal integrals are the literal bodies of
`BFSSFixed52NativeLiteralMargin`, and the conditional native margin reaches BT's
quarter-energy statement.

* `literalMass_eq_lit`, `literalH_eq_lit`, `literalA_eq_lit`: BT's `literalMass`, `literalH`,
  `literalA` (`BFSSFixed52WeightedIntegral`, qualified by BT/BU) equal `litMass`, `litH`, `litA` at
  `originalFixed52Seed`, by unfolding `ordinaryChargeField = kineticField + potentialField`.
* `fixed52_conditional_quarter_energy`: the seven O5 identities at the seed, with one common `N`,
  give `‖normalizedWeightedOutput (1/4)‖² / 16 < 25/66`.

BT environment: restored from the qualified BU closure artifact 17327040900 (digest-checked).
The O5 identities are explicit option-B hypotheses. Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 400000

namespace FCP.BFSSFixed52LiteralBoundary

open MeasureTheory
open FCP.BFSSFixed52 OAI.BFSSQuantum
open FCP.BFSSFixed52MassBridge FCP.BFSSFixed52PotentialBridge FCP.BFSSFixed52HSplit
open FCP.BFSSFixed52KineticExpand FCP.BFSSFixed52KineticBridge FCP.BFSSFixed52NativePotentialBridge
open FCP.BFSSFixed52ACorr FCP.BFSSFixed52CorrExpand FCP.BFSSFixed52GradientKernels
open FCP.BFSSFixed52NativeAOps FCP.BFSSFixed52NativeLiteralMargin

noncomputable section

local notation "MPd" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "seed" => FCP.BFSSFixed52Independent.originalFixed52Seed

theorem literalMass_eq_lit : FCP.BFSSFixed52WeightedIntegral.literalMass = litMass seed := by
  unfold FCP.BFSSFixed52WeightedIntegral.literalMass litMass
  rfl

theorem literalH_eq_lit : FCP.BFSSFixed52WeightedIntegral.literalH = litH seed := by
  unfold FCP.BFSSFixed52WeightedIntegral.literalH litH FCP.BFSSFixed52ChargeOutput.ordinaryChargeField
    FCP.BFSSFixed52ChargeOutput.kineticField FCP.BFSSMOLL2H0.potentialField
  rfl

theorem literalA_eq_lit : FCP.BFSSFixed52WeightedIntegral.literalA = litA seed := by
  unfold FCP.BFSSFixed52WeightedIntegral.literalA litA FCP.BFSSFixed52ChargeOutput.ordinaryChargeField
    FCP.BFSSFixed52ChargeOutput.kineticField FCP.BFSSMOLL2H0.potentialField
  rfl

/-- **Conditional quarter-energy bound.** BT's quarter-energy statement for the fixed-52 trial,
under the seven O5 identities at the seed with one common `N`. -/
theorem fixed52_conditional_quarter_energy (N : ℝ)
    (hmass : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPair Sn Un (originalTrialCore MPd seed) l r x = N * massPoly l r x)
    (hy : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPairY Sn Un (originalTrialCore MPd seed) Yn l r x = N * famPoly yPair l r x)
    (htau : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      tauR Sn Un (originalTrialCore MPd seed) l r x = N * rowsScal (tauRows l r) x)
    (hnu : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x, ∀ j k,
      (nuMat Sn Un (originalTrialCore MPd seed) l r x j k +
        nuMat Sn Un (originalTrialCore MPd seed) l r x k j) / 2 = N * rowsMat (nuRows l r) x j k)
    (ht : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x, ∀ j k,
      (nuOf x (fun i j => tR Sn Un (originalTrialCore MPd seed) Btn l r x (i, j)) j k +
        nuOf x (fun i j => tR Sn Un (originalTrialCore MPd seed) Btn l r x (i, j)) k j) / 2 =
        2 * N * rowsMat (tRows l r) x j k)
    (hb : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      betaR Sn Un (originalTrialCore MPd seed) Btn l r x = 2 * N * rowsScal (betaRows l r) x)
    (hv : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPairY Sn Un (originalTrialCore MPd seed) CVn l r x =
        Real.sqrt 2 * N * rowsScal (vRows l r) x) :
    ‖FCP.BFSSFixed52WeightedTrial.normalizedWeightedOutput (show 0 < (1 / 4 : ℝ) by norm_num)‖ ^ 2 /
      16 < 25 / 66 := by
  rw [FCP.BFSSFixed52WeightedIntegral.fixed52_quarter_energy_iff, literalA_eq_lit, literalH_eq_lit,
    literalMass_eq_lit]
  have hpos : 0 < litMass seed := literalMass_eq_lit ▸ FCP.BFSSFixed52WeightedIntegral.literalMass_pos
  exact literal_margin seed N hmass hy htau hnu ht hb hv hpos

end

#print axioms literalMass_eq_lit
#print axioms literalH_eq_lit
#print axioms literalA_eq_lit
#print axioms fixed52_conditional_quarter_energy

end FCP.BFSSFixed52LiteralBoundary
