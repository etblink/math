import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52AccumulatorMerge
import diagnostics.BFSSFixed52SparseAccumulatorAudit

/-! Independent transfer of merged sparse cancellation to the original seed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18G

attribute [local irreducible] pairedAlgebraData planeOutputSupport
attribute [local irreducible] blockCheck mergedPlaneZero

theorem original_fixed52_merged_accumulator_annihilation (i : SpaceIndex) (hi : i ≠ 8)
    (hcheck : ∀ b : Fin 256, blockCheck b.val = true)
    (hreal : mergedPlaneZero i phaseReal = true)
    (himag : mergedPlaneZero i phaseImag = true) :
    planeK pairedAlgebraData i originalFixed52Seed = 0 := by
  apply original_fixed52_forward_annihilation i hi hcheck
  intro m _
  exact ⟨mergedPlaneZero_sound i phaseReal hreal m,
    mergedPlaneZero_sound i phaseImag himag m⟩

#print axioms original_fixed52_merged_accumulator_annihilation

end
end FCP.BFSSFixed52Independent
