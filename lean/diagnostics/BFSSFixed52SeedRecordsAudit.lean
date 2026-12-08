import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52SeedRecords
import diagnostics.BFSSFixed52SparseSupportAudit

/-! Transfer a record-sum cancellation certificate to the unchanged original seed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18G

attribute [local irreducible] pairedAlgebraData planeOutputSupport residualReal residualImag
attribute [local irreducible] recordSeed seedCoefficient orderedBlock

theorem original_fixed52_record_sums_annihilation (i : SpaceIndex) (hi : i ≠ 8)
    (horder : ∀ b : Fin 256, orderedBlock b.val)
    (h : ∀ m : Fin (2 ^ 24), m.val ∈ planeOutputSupport i →
      residualReal recordSeed i m = 0 ∧ residualImag recordSeed i m = 0) :
    planeK pairedAlgebraData i originalFixed52Seed = 0 := by
  have hf : (fun m : Fin (2 ^ 24) => seedCoefficient m.val) = recordSeed := by
    funext m
    apply seedCoefficient_eq_recordSeed
    have hb := m.isLt
    change m.val < 16777216 at hb
    exact horder ⟨m.val / 65536, by omega⟩
  apply original_fixed52_support_annihilation i hi
  rw [hf]
  exact h

#print axioms original_fixed52_record_sums_annihilation

end
end FCP.BFSSFixed52Independent
