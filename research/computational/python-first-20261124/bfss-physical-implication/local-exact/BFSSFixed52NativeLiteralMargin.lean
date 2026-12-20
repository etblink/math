import BFSSFixed52NativeAAssembly
import BFSSFixed52TrialMargin

/-! FIXED52 literal-form boundary and conditional native margin (owner option B).

`litMass`, `litH`, `litA` are BT's `literalMass`, `literalH`, `literalA` with
`ordinaryChargeField = kineticField + potentialField` unfolded. They are written with `fderiv` of
`originalGaussianTrial pairedAlgebraData v` and `potentialOperator`, the textual bodies of BT's
definitions (`BFSSFixed52WeightedIntegral`, `BFSSFixed52ChargeOutput`). BT's own module is not
buildable in the local tree, because it imports an archived diagnostics checkpoint. The
identification `literal* = lit*` at `v = originalFixed52Seed` is therefore left to the integrated
CI gate, as a definitional unfolding.

* `litMass_eq`, `litH_eq`, `litA_eq`: each is `N ·` the local assembled quantity, under the O5
  identities with ONE common `N` (mass for M; mass, y, τ, ν for H; all seven for A).
* `literal_margin`: if moreover `0 < litMass v` (BT proves this for the seed as
  `literalMass_pos`), then `66 (litA + litH/16) < 25 litMass`. The common `N` cancels, so `N = 1`
  is not needed. Only one common positive `N` is. The `1/16` inside `litH`/`litA` is BT's
  normalization and matches `native_charge_H`/`native_charge_A`. The `/16` in the margin is
  `ε² = (1/4)²` from `fixed52_quarter_energy_iff`.

Finite-fixture agreement of O5 (computation) is evidence for these universal hypotheses, not a
proof of them. Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 400000

namespace FCP.BFSSFixed52NativeLiteralMargin

open MeasureTheory MvPolynomial
open scoped InnerProductSpace SchwartzMap
open FCP.BFSSFixed52 OAI.BFSSQuantum

noncomputable section

local notation "MPd" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData

open FCP.BFSSFixed52MassBridge FCP.BFSSFixed52PotentialBridge FCP.BFSSFixed52HSplit
open FCP.BFSSFixed52KineticExpand FCP.BFSSFixed52KineticBridge FCP.BFSSFixed52NativePotentialBridge
open FCP.BFSSFixed52ASplit FCP.BFSSFixed52ACommon FCP.BFSSFixed52CorrExpand FCP.BFSSFixed52ACorr
open FCP.BFSSFixed52GradientKernels FCP.BFSSFixed52NativeAOps FCP.BFSSFixed52WeightAlgebra
open FCP.BFSSFixed52NativeTrialSchwartz FCP.BFSSFixed52NativeABridge FCP.BFSSFixed52NativeAAssembly
open FCP.BFSSFixed52TrialContribs

/-- BT's `literalMass` body. -/
def litMass (v : Fermion 2) : ℝ := ∫ x : Boson 2, ‖originalGaussianTrial MPd v x‖ ^ 2

/-- BT's `literalH` body (`ordinaryChargeField` unfolded). -/
def litH (v : Fermion 2) : ℝ :=
  (1 / 16 : ℝ) * ∑ α : SpinIndex, ∫ x : Boson 2,
        ‖(∑ i : SpaceIndex, ∑ A : ColorIndex 2, ∑ b : SpinIndex,
          (-Complex.I * (AlgebraData.gamma MPd i α b : ℂ)) •
            AlgebraData.theta MPd b A
              (fderiv ℝ (originalGaussianTrial MPd v) x (EuclideanSpace.single (i, A) 1))) +
          FCP.BFSSMOLL2G0.potentialOperator MPd α x (originalGaussianTrial MPd v x)‖ ^ 2

/-- BT's `literalA` body (`ordinaryChargeField` unfolded). -/
def litA (v : Fermion 2) : ℝ :=
  (1 / 16 : ℝ) * ∑ α : SpinIndex, ∫ x : Boson 2, ‖x‖ ^ 2 *
        ‖(∑ i : SpaceIndex, ∑ A : ColorIndex 2, ∑ b : SpinIndex,
          (-Complex.I * (AlgebraData.gamma MPd i α b : ℂ)) •
            AlgebraData.theta MPd b A
              (fderiv ℝ (originalGaussianTrial MPd v) x (EuclideanSpace.single (i, A) 1))) +
          FCP.BFSSMOLL2G0.potentialOperator MPd α x (originalGaussianTrial MPd v x)‖ ^ 2

/-- The literal charge integrand, in the Schwartz form of `native_charge_H`/`native_charge_A`. -/
theorem charge_pt (v : Fermion 2) (α : SpinIndex) (x : Boson 2) :
    ‖(∑ i : SpaceIndex, ∑ A : ColorIndex 2, ∑ b : SpinIndex,
          (-Complex.I * (AlgebraData.gamma MPd i α b : ℂ)) •
            AlgebraData.theta MPd b A (FCP.BFSSFixed52ChargeIBP.dpart (i, A) (trialSchwartz MPd v) x)) +
          FCP.BFSSMOLL2G0.potentialOperator MPd α x (trialSchwartz MPd v x)‖ ^ 2 =
      ‖(∑ i : SpaceIndex, ∑ A : ColorIndex 2, ∑ b : SpinIndex,
          (-Complex.I * (AlgebraData.gamma MPd i α b : ℂ)) •
            AlgebraData.theta MPd b A
              (fderiv ℝ (originalGaussianTrial MPd v) x (EuclideanSpace.single (i, A) 1))) +
          FCP.BFSSMOLL2G0.potentialOperator MPd α x (originalGaussianTrial MPd v x)‖ ^ 2 := by
  have hψ : originalGaussianTrial MPd v =
      FCP.BFSSFixed52.trial Sn Un (originalTrialCore MPd v) FCP.BFSSFixed52.gaussianProfile := rfl
  simp only [hψ, trial_dpart, trial_apply, ed]

theorem litMass_eq (v : Fermion 2) (N : ℝ)
    (hmass : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPair Sn Un (originalTrialCore MPd v) l r x = N * massPoly l r x) :
    litMass v = N * massLoc :=
  gaussian_mass_bridge MPd v N hmass

theorem litH_eq (v : Fermion 2) (N : ℝ)
    (hmass : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPair Sn Un (originalTrialCore MPd v) l r x = N * massPoly l r x)
    (hy : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPairY Sn Un (originalTrialCore MPd v) Yn l r x = N * famPoly yPair l r x)
    (htau : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      tauR Sn Un (originalTrialCore MPd v) l r x = N * rowsScal (tauRows l r) x)
    (hnu : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x, ∀ j k,
      (nuMat Sn Un (originalTrialCore MPd v) l r x j k +
        nuMat Sn Un (originalTrialCore MPd v) l r x k j) / 2 = N * rowsMat (nuRows l r) x j k) :
    litH v = N * HLoc := by
  rw [← native_charge_H v N hmass hy htau hnu, litH]
  refine congrArg ((1 / 16 : ℝ) * ·) (Finset.sum_congr rfl fun α _ =>
    integral_congr_ae (Filter.Eventually.of_forall fun x => (charge_pt v α x).symm))

theorem litA_eq (v : Fermion 2) (N : ℝ)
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
    litA v = N * auxLoc := by
  rw [← native_charge_A v N hmass hy htau hnu ht hb hv, litA]
  refine congrArg ((1 / 16 : ℝ) * ·) (Finset.sum_congr rfl fun α _ =>
    integral_congr_ae (Filter.Eventually.of_forall fun x =>
      congrArg (‖x‖ ^ 2 * ·) (charge_pt v α x).symm))

theorem massLoc_pos : 0 < massLoc := by
  rw [FCP.BFSSFixed52TrialMargin.massLoc_eq]
  exact mul_pos (FCP.BFSSFixed52ScalarMargin.gaussian_common_scale_pos (by norm_num))
    (by exact_mod_cast (show (0 : ℚ) < FCP.BFSSFixed52TrialMargin.Mq by
      unfold FCP.BFSSFixed52TrialMargin.Mq; norm_num))

/-- **Conditional native margin.** Under the seven O5 identities with one common `N` and
`0 < litMass v`, the literal quarter-energy margin holds. -/
theorem literal_margin (v : Fermion 2) (N : ℝ)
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
      rowPairY Sn Un (originalTrialCore MPd v) CVn l r x = Real.sqrt 2 * N * rowsScal (vRows l r) x)
    (hpos : 0 < litMass v) :
    66 * (litA v + litH v / 16) < 25 * litMass v := by
  have hM := litMass_eq v N hmass
  have hN : 0 < N := by
    rw [hM] at hpos
    exact pos_of_mul_pos_left hpos massLoc_pos.le
  rw [litA_eq v N hmass hy htau hnu ht hb hv, litH_eq v N hmass hy htau hnu, hM]
  have h := FCP.BFSSFixed52TrialMargin.trial_local_margin
  nlinarith [mul_lt_mul_of_pos_left h hN]

end

#print axioms charge_pt
#print axioms litMass_eq
#print axioms litH_eq
#print axioms litA_eq
#print axioms massLoc_pos
#print axioms literal_margin

end FCP.BFSSFixed52NativeLiteralMargin
