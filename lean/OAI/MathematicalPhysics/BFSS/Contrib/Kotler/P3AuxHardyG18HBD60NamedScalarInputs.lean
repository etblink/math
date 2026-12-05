import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD60R3RegulatedEigenTwoPointwise
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD60SourcePremises
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD60BosonScalarInterface

/-! Bind each original scalar input independently before composing the scalar interface. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD60NamedScalarInputs
noncomputable section
open MeasureTheory OAI.BFSSQuantum
open OAI.BFSSQuantum.AlgebraData (coreToL2)
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyG18HBD36 FCP.BFSSP3AuxHardyG18HBD37 FCP.BFSSP3AuxHardyG18HBD38
open FCP.BFSSP3AuxHardyG18HBD41 FCP.BFSSP3AuxHardyG18HBD60R3
open FCP.BFSSP3AuxHardyG18HBD60SourcePremises FCP.BFSSP3AuxHardyG18HBD60BosonScalarInterface

def diagonalInput (M : AlgebraData 2) (ε : ℝ) (f : SmoothCore 2) : Boson 2 → ℂ :=
  fun x => inner ℂ (f x) (originalRegulatedAnticommutatorValue M ε f x)

def cutoffInput (M : AlgebraData 2) (ε : ℝ) (f : SmoothCore 2) : Boson 2 → ℂ :=
  fun x => inner ℂ (f x) (originalRegulatedCutoffCorrectionValue M ε f x)

def massInput (ε : ℝ) (f : SmoothCore 2) : Boson 2 → ℝ :=
  fun x => regulatedHardyWeight ε x * ‖f x‖ ^ 2

def massValue {ε : ℝ} (hε : 0 < ε) (f : SmoothCore 2) : ℝ :=
  ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2

theorem diagonalInput_pointwise (M : AlgebraData 2) (ε : ℝ) (f : SmoothCore 2)
    (hJ : ∀ x : Boson 2, originalFourPlaneGeneratorValue M f x = (2 : ℂ) • f x) :
    ∀ x, diagonalInput M ε f x = ((2 * massInput ε f x : ℝ) : ℂ) + cutoffInput M ε f x :=
  fun x => originalRegulatedEigenTwo_pointwise M ε f x (hJ x)

#print axioms diagonalInput_pointwise

theorem cutoffInput_integrable (M : AlgebraData 2) {ε : ℝ} (hε : 0 < ε) (f : SmoothCore 2) :
    Integrable (cutoffInput M ε f) originalBosonMeasure :=
  originalRegulatedCutoff_inner_integrable M hε f

#print axioms cutoffInput_integrable

theorem massInput_integrable {ε : ℝ} (hε : 0 < ε) (f : SmoothCore 2) :
    Integrable (massInput ε f) originalBosonMeasure :=
  originalRegulatedMass_integrable hε f

#print axioms massInput_integrable

theorem massInput_integral_eq {ε : ℝ} (hε : 0 < ε) (f : SmoothCore 2) :
    (∫ x, massInput ε f x ∂originalBosonMeasure) = massValue hε f :=
  (originalRegulatedReciprocal_core_norm_sq hε f).symm

#print axioms massInput_integral_eq
end
end FCP.BFSSP3AuxHardyG18HBD60NamedScalarInputs
