import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD35RegulatedGraphLimit
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD59SmoothColumnRegulatedMoments
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD60NamedMixedEstimate
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD67BHighestSpinorCoreGenerator

/-! Insert the qualified highest-spinor premises into the original regulated Hardy estimate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD68A
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxR0B2AOriginalReciprocalFullL2BoundedAction
open FCP.BFSSP3AuxHardyG18HBD35 FCP.BFSSP3AuxHardyG18HBD37 FCP.BFSSP3AuxHardyG18HBD39
open FCP.BFSSP3AuxHardyG18HBD46 FCP.BFSSP3AuxHardyG18HBD59
open FCP.BFSSP3AuxHardyG18HBD60NamedScalarInputs FCP.BFSSP3AuxHardyG18HBD60NamedMixedEstimate
open FCP.BFSSP3AuxHardyG18HBD67A FCP.BFSSP3AuxHardyG18HBD67B
open scoped BigOperators

private theorem mixed_of_diagonal_and_cutoff {A E d c : ℝ}
    (hdiag : d = 2 * A + c) (hupper : d ≤ 8 * Real.sqrt (E * A / 28))
    (hcut : |c| ≤ 2 * Real.sqrt (8 / 28 : ℝ) * A) :
    2 * A ≤ 8 * Real.sqrt (E * A / 28) + 2 * Real.sqrt (8 / 28 : ℝ) * A := by
  have hlow := (neg_le_abs c).trans hcut
  linarith only [hdiag, hupper, hlow]

attribute [local irreducible] pairedAlgebraData fourPlaneHighestSpinor
  massValue diagonalValue cutoffValue originalFourPlaneGeneratorValue

theorem pairedHighestSpinor_mixed_le {ε : ℝ} (hε : 0 < ε)
    (η : SpinIndex → SmoothCore 2) (hc : PairedSmoothColumnIntertwines η) :
    let f : SmoothCore 2 := ∑ a : SpinIndex, fourPlaneHighestSpinor a • η a
    2 * massValue hε f ≤ 8 * Real.sqrt (pairedAlgebraData.coreForm f * massValue hε f / 28) +
      2 * Real.sqrt (8 / 28 : ℝ) * massValue hε f := by
  intro f
  have hmoment : OriginalRegulatedNinthAxisMoment ε f :=
    originalRegulatedNinthAxisMoment_smoothColumn_sum hε η hc fourPlaneHighestSpinor
  have hgenerator : ∀ X : Boson 2,
      originalFourPlaneGeneratorValue pairedAlgebraData f X = (2 : ℂ) • f X :=
    pairedHighestSpinorCore_eigen η hc
  exact mixed_of_diagonal_and_cutoff (diagonalValue_eq pairedAlgebraData hε f hgenerator)
    (diagonalValue_le pairedAlgebraData hε f hmoment) (cutoffValue_abs_le pairedAlgebraData hε f hmoment)

#print axioms pairedHighestSpinor_mixed_le

theorem pairedHighestSpinor_regulatedHardy {ε : ℝ} (hε : 0 < ε)
    (η : SpinIndex → SmoothCore 2) (hc : PairedSmoothColumnIntertwines η) :
    let f : SmoothCore 2 := ∑ a : SpinIndex, fourPlaneHighestSpinor a • η a
    ‖originalReciprocalFullL2CLM hε (coreToL2 f)‖ ^ 2 ≤
      regulatedHardyConstant * pairedAlgebraData.coreForm f := by
  intro f
  have hmixed : 2 * massValue hε f ≤ 8 * Real.sqrt (pairedAlgebraData.coreForm f * massValue hε f / 28) +
      2 * Real.sqrt (8 / 28 : ℝ) * massValue hε f := pairedHighestSpinor_mixed_le hε η hc
  unfold massValue at hmixed
  exact regulatedHardy_of_mixedEstimate (sq_nonneg _) (pairedAlgebraData.coreForm_nonneg f) hmixed

#print axioms pairedHighestSpinor_regulatedHardy
end
end FCP.BFSSP3AuxHardyG18HBD68A
