import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52GaussianProfile
import diagnostics.BFSSFixed52PolynomialCoresAudit

/-! Read the first derivative of the literal Gaussian trial on the original paired carriers. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A

attribute [local irreducible] pairedAlgebraData

theorem original_gaussian_trial_hasDerivAt_zero (v : Fermion 2) (X : Boson 2) :
    HasDerivAt (fun t : ℝ => originalGaussianTrial pairedAlgebraData v (t • X))
      ((firstJetCoefficient : ℝ) •
        coreY (fun a i => (originalTrialK pairedAlgebraData a i).restrictScalars ℝ)
          (trialCoordinates X) v) 0 := by
  exact original_polynomial_trial_hasDerivAt_zero v gaussianProfile X
    (fun j => ⟨0, gaussianProfile_hasDerivAt_zero j X⟩)
    (fun j => by simpa only [zero_smul] using gaussianProfile_zero (widths j))

#print axioms original_gaussian_trial_hasDerivAt_zero
end
end FCP.BFSSFixed52Independent
