import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD67BHighestSpinorCoreGenerator
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD59SmoothColumnRegulatedMoments

/-! The same literal core vector satisfies the generator and ninth-axis moment premises. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD67BIndependent
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD37 FCP.BFSSP3AuxHardyG18HBD39
open FCP.BFSSP3AuxHardyG18HBD46 FCP.BFSSP3AuxHardyG18HBD59
open FCP.BFSSP3AuxHardyG18HBD67A FCP.BFSSP3AuxHardyG18HBD67B
open scoped BigOperators

theorem original_highest_spinor_core_premises {ε : ℝ} (hε : 0 < ε)
    (η : SpinIndex → SmoothCore 2) (hc : PairedSmoothColumnIntertwines η) :
    OriginalRegulatedNinthAxisMoment ε (∑ a : SpinIndex, fourPlaneHighestSpinor a • η a) ∧
      ∀ X : Boson 2, originalFourPlaneGeneratorValue pairedAlgebraData
          (∑ a : SpinIndex, fourPlaneHighestSpinor a • η a) X =
        (2 : ℂ) • (∑ a : SpinIndex, fourPlaneHighestSpinor a • η a) X :=
  ⟨originalRegulatedNinthAxisMoment_smoothColumn_sum hε η hc fourPlaneHighestSpinor,
    pairedHighestSpinorCore_eigen η hc⟩

#print axioms original_highest_spinor_core_premises
end
end FCP.BFSSP3AuxHardyG18HBD67BIndependent
