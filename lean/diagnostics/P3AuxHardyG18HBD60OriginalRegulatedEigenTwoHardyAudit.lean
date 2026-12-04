import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD35RegulatedGraphLimit
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD60RegulatedEigenTwoEstimate

/-! Check the conditional literal Hardy constant at the original paired source. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD60Independent
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyG18HBD35 FCP.BFSSP3AuxHardyG18HBD37
open FCP.BFSSP3AuxHardyG18HBD39 FCP.BFSSP3AuxHardyG18HBD60

theorem original_paired_regulated_hardy_of_generator_eigen_two {ε : ℝ} (hε : 0 < ε)
    (f : SmoothCore 2) (hiso : OriginalRegulatedNinthAxisMoment ε f)
    (hJ : ∀ x : Boson 2, originalFourPlaneGeneratorValue pairedAlgebraData f x = (2 : ℂ) • f x) :
    ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 ≤
      regulatedHardyConstant * pairedAlgebraData.coreForm f :=
  regulatedHardy_of_mixedEstimate (sq_nonneg _) (pairedAlgebraData.coreForm_nonneg f)
    (originalRegulatedEigenTwo_mixed_le pairedAlgebraData hε f hiso hJ)

#print axioms original_paired_regulated_hardy_of_generator_eigen_two
end
end FCP.BFSSP3AuxHardyG18HBD60Independent
