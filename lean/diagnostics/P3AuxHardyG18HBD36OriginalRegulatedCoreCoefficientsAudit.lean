import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD36RegulatedCoreCoefficients
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSCSQF1OriginalNativeChargeForm

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD36Independent
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxR0AOriginalRadialScalar
open FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyG5OriginalPotentialTauCAR FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic
open FCP.BFSSP3AuxHardyX0OriginalXiNormAndCutoff FCP.BFSSP3AuxHardyG18HBD36
open MeasureTheory
open scoped BigOperators

theorem original_paired_regulated_core_coefficient_bounds {ε : ℝ} (hε : 0 < ε)
    (f : SmoothCore 2) :
    let w : Boson 2 → ℝ := fun x => (originalRadialWeight ε x ^ 2)⁻¹
    (∫ x, w x ^ 2 * (∑ A : ColorIndex 2, (x (8, A)) ^ 2) * ‖f x‖ ^ 2) =
      (∫ x, w x ^ 2 * ‖x‖ ^ 2 * ‖f x‖ ^ 2) / 9 →
    ((∫ x, w x ^ 2 * (∑ a : SpinIndex,
      ‖originalHardyXi pairedAlgebraData a x (f x)‖ ^ 2)) ≤
      8 * ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2) ∧
    ((∫ x, w x ^ 2 * (∑ a : SpinIndex,
      ‖(∑ t : Fin 4, originalHardyTau pairedAlgebraData (planeLeft t) (planeRight t) a x)
        (f x)‖ ^ 2)) ≤
      (1 / 28 : ℝ) * ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2) := by
  intro w hiso
  exact ⟨originalRegulatedXi_integral_le pairedAlgebraData hε f,
    originalRegulatedTau_integral_le pairedAlgebraData hε f hiso⟩

#print axioms original_paired_regulated_core_coefficient_bounds
end
end FCP.BFSSP3AuxHardyG18HBD36Independent
