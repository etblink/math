import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD52PhysicalHaarAverage
import diagnostics.P3AuxHardyG18HBD51OriginalSmoothHaarCoreAudit

/-! Recover pointwise gauge equivariance of the original smooth-core representative. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD52Independent
noncomputable section
open OAI.BFSSQuantum
open OAI.BFSSQuantum.AlgebraData (coreToL2)
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J
open FCP.BFSSP3AuxHardyG18HBD47 FCP.BFSSP3AuxHardyG18HBD49
open FCP.BFSSP3AuxHardyG18HBD51Independent FCP.BFSSP3AuxHardyG18HBD52

theorem original_pointwise_column_average_invariantCore
    (η : SpinIndex → pairedGaugeData.invariantCore) (R : ℝ)
    (hη : ∀ (b : SpinIndex) (X : Boson 2), R < ‖X‖ → (η b).val X = 0)
    (a : SpinIndex) :
    ∃ φ : pairedGaugeData.invariantCore,
      (∀ X : Boson 2, φ.val X = pairedPointwiseColumnAverage (fun b => (η b).val) a X) ∧
      tsupport (φ.val : Boson 2 → Fermion 2) ⊆ Metric.closedBall 0 R ∧
      coreToL2 φ.val = pairedSpinColumnAverage (fun b => coreToL2 (η b).val) a ∧
      ∀ (g : GaugeGroup 2) (X : Boson 2),
        φ.val (pairedGaugeData.boson g X) = pairedGaugeData.fermion g (φ.val X) := by
  obtain ⟨φ, hpoint, hsupport, hL2⟩ :=
    original_pointwise_column_average_smoothCore (fun b => (η b).val) R hη a
  have hphysical := pairedSpinColumnAverage_mem_physical (fun b => (η b).val)
    (fun b => (η b).property) a
  have hφ : φ ∈ pairedGaugeData.invariantCore := by
    change coreToL2 φ ∈ pairedGaugeData.physicalSpace
    rw [hL2]
    exact hphysical
  let ψ : pairedGaugeData.invariantCore := ⟨φ, hφ⟩
  exact ⟨ψ, hpoint, hsupport, hL2, pairedGaugeData.invariantCore_equivariant ψ⟩

#print axioms original_pointwise_column_average_invariantCore

end
end FCP.BFSSP3AuxHardyG18HBD52Independent
