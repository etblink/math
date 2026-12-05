import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD60R3RegulatedEigenTwoPointwise
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD60ScalarIntegration
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD60SourcePremises

/-! Join separately qualified source premises with the standalone scalar theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD60IntegratedJoinR2
noncomputable section
open MeasureTheory OAI.BFSSQuantum
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD37 FCP.BFSSP3AuxHardyG18HBD38
open FCP.BFSSP3AuxHardyG18HBD41 FCP.BFSSP3AuxHardyG18HBD60R3
open FCP.BFSSP3AuxHardyG18HBD60SourcePremises FCP.BFSSP3AuxHardyG18HBD60ScalarIntegration

private theorem pointwise_for_integral (M : AlgebraData 2) (ε : ℝ)
    (f : SmoothCore 2)
    (hJ : ∀ x : Boson 2, originalFourPlaneGeneratorValue M f x = (2 : ℂ) • f x) :
    ∀ x : Boson 2,
      inner ℂ (f x) (originalRegulatedAnticommutatorValue M ε f x) =
        ((2 * (regulatedHardyWeight ε x * ‖f x‖ ^ 2) : ℝ) : ℂ) +
          inner ℂ (f x) (originalRegulatedCutoffCorrectionValue M ε f x) :=
  fun x => originalRegulatedEigenTwo_pointwise M ε f x (hJ x)

#check pointwise_for_integral

private theorem mass_integral_eq {ε : ℝ} (hε : 0 < ε) (f : SmoothCore 2) :
    (∫ x : Boson 2, regulatedHardyWeight ε x * ‖f x‖ ^ 2) =
      ‖originalReciprocalFullL2CLM hε (OAI.BFSSQuantum.AlgebraData.coreToL2 f)‖ ^ 2 :=
  (originalRegulatedReciprocal_core_norm_sq hε f).symm

#check mass_integral_eq

/-- Source-exact integrated diagonal equality, conditional on the literal generator equation. -/
theorem originalRegulatedEigenTwo_diagonal_re (M : AlgebraData 2) {ε : ℝ}
    (hε : 0 < ε) (f : SmoothCore 2)
    (hJ : ∀ x : Boson 2, originalFourPlaneGeneratorValue M f x = (2 : ℂ) • f x) :
    (∫ x : Boson 2, inner ℂ (f x) (originalRegulatedAnticommutatorValue M ε f x)).re =
      2 * ‖originalReciprocalFullL2CLM hε (OAI.BFSSQuantum.AlgebraData.coreToL2 f)‖ ^ 2 +
        (∫ x : Boson 2, inner ℂ (f x) (originalRegulatedCutoffCorrectionValue M ε f x)).re := by
  let t : Boson 2 → ℂ := fun x => inner ℂ (f x) (originalRegulatedAnticommutatorValue M ε f x)
  let c : Boson 2 → ℂ := fun x => inner ℂ (f x) (originalRegulatedCutoffCorrectionValue M ε f x)
  let m : Boson 2 → ℝ := fun x => regulatedHardyWeight ε x * ‖f x‖ ^ 2
  let A : ℝ := ‖originalReciprocalFullL2CLM hε (OAI.BFSSQuantum.AlgebraData.coreToL2 f)‖ ^ 2
  have hp : ∀ x, t x = ((2 * m x : ℝ) : ℂ) + c x :=
    pointwise_for_integral M ε f hJ
  have hm : Integrable m := originalRegulatedMass_integrable hε f
  have hc : Integrable c := originalRegulatedCutoff_inner_integrable M hε f
  have hA : (∫ x : Boson 2, m x) = A := mass_integral_eq hε f
  have h := integrate_diagonal_of_pointwise (volume : Measure (Boson 2)) t c m A hp hm hc hA
  exact h

#print axioms originalRegulatedEigenTwo_diagonal_re
end
end FCP.BFSSP3AuxHardyG18HBD60IntegratedJoinR2
