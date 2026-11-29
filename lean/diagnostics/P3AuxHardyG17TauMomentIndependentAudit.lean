import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG17TauMoment
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxR0AOriginalRadialScalar
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSCSQF1OriginalNativeChargeForm

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG17TauMomentIndependent
noncomputable section
open OAI OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSP3AuxHardyG5OriginalPotentialTauCAR
open FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic
open FCP.BFSSP3AuxR0AOriginalRadialScalar
open FCP.BFSSP3AuxHardyG17TauMoment
open MeasureTheory
open scoped BigOperators

theorem pairedHardyTauRegulatedMomentAudit (ε : ℝ) (η : Boson 2 → Fermion 2) :
    let w : Boson 2 → ℝ := fun X => (originalRadialWeight ε X ^ 2)⁻¹ ^ 2
    Integrable (fun X => w X * ‖X‖ ^ 2 * ‖η X‖ ^ 2) →
    Integrable (fun X => w X * (∑ A : ColorIndex 2, (X (8, A)) ^ 2) * ‖η X‖ ^ 2) →
    (∫ X, w X * (∑ A : ColorIndex 2, (X (8, A)) ^ 2) * ‖η X‖ ^ 2) =
      (∫ X, w X * ‖X‖ ^ 2 * ‖η X‖ ^ 2) / 9 →
    (∫ X, w X * (∑ α : SpinIndex,
      ‖(∑ t : Fin 4, originalHardyTau pairedAlgebraData (planeLeft t) (planeRight t) α X) (η X)‖ ^ 2)) =
    (1 / 28 : ℝ) * ∫ X, w X * ‖X‖ ^ 2 * ‖η X‖ ^ 2 := by
  intro w hr h9 hiso
  exact originalHardyTau_weighted_integral pairedAlgebraData w η hr h9 hiso

#print axioms pairedHardyTauRegulatedMomentAudit
end
end FCP.BFSSP3AuxHardyG17TauMomentIndependent
