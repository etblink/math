import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52BlockCheck
import diagnostics.BFSSFixed52SeedRecordsAudit

/-! Transfer checked block order and sparse record cancellation to the original seed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18G

attribute [local irreducible] pairedAlgebraData planeOutputSupport residualReal residualImag
attribute [local irreducible] recordSeed blockCheck orderedBlock

theorem original_fixed52_checked_blocks_annihilation (i : SpaceIndex) (hi : i ≠ 8)
    (hcheck : ∀ b : Fin 256, blockCheck b.val = true)
    (h : ∀ m : Fin (2 ^ 24), m.val ∈ planeOutputSupport i →
      residualReal recordSeed i m = 0 ∧ residualImag recordSeed i m = 0) :
    planeK pairedAlgebraData i originalFixed52Seed = 0 := by
  apply original_fixed52_record_sums_annihilation i hi
  · intro b
    exact (blockCheck_sound b.val (hcheck b)).1
  · exact h

#print axioms original_fixed52_checked_blocks_annihilation

end
end FCP.BFSSFixed52Independent
