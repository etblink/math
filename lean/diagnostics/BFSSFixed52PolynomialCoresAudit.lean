import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52PolynomialCores
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG1APairedThetaProbe

/-! Read the frozen first derivative with the literal paired polynomial core operators. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A

attribute [local irreducible] pairedAlgebraData

theorem original_polynomial_trial_hasDerivAt_zero
    (v : Fermion 2) (profile : ℚ × ℚ → Boson 2 → ℝ) (X : Boson 2)
    (hp : ∀ w : Fin 2, ∃ d : ℝ, HasDerivAt (fun t : ℝ => profile (widths w) (t • X)) d 0)
    (hp0 : ∀ w : Fin 2, profile (widths w) ((0 : ℝ) • X) = 1) :
    HasDerivAt (fun t : ℝ => trial (invariantS ∘ trialCoordinates) (invariantU ∘ trialCoordinates)
      (originalTrialCore pairedAlgebraData v) profile (t • X))
      ((firstJetCoefficient : ℝ) •
        coreY (fun a i => (originalTrialK pairedAlgebraData a i).restrictScalars ℝ) (trialCoordinates X) v) 0 := by
  have hs (t : ℝ) :
      (invariantS ∘ trialCoordinates) (t • X) = t ^ 2 * (invariantS ∘ trialCoordinates) X := by
    simp only [Function.comp_apply, trialCoordinates_smul, invariantS_smul]
  have hu (t : ℝ) :
      (invariantU ∘ trialCoordinates) (t • X) = t ^ 4 * (invariantU ∘ trialCoordinates) X := by
    simp only [Function.comp_apply, trialCoordinates_smul, invariantU_smul]
  simpa only [originalTrialCore_linear] using
    trial_hasDerivAt_zero _ _ _ profile X hs hu
      (fun f p t => originalTrialCore_smul pairedAlgebraData v f p t X) hp hp0

#print axioms original_polynomial_trial_hasDerivAt_zero
end
end FCP.BFSSFixed52Independent
