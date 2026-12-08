import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52IntegerResidual
import diagnostics.BFSSFixed52IntegerGatherAudit

/-! Consume only integer equalities to prove original generator annihilation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18G

attribute [local irreducible] pairedAlgebraData packedStarResidual residualReal residualImag

theorem original_fixed52_integer_sums_annihilation (i : SpaceIndex) (hi : i ≠ 8)
    (h : ∀ m : Fin (2 ^ 24),
      residualReal (fun a => seedCoefficient a.val) i m = 0 ∧
      residualImag (fun a => seedCoefficient a.val) i m = 0) :
    planeK pairedAlgebraData i originalFixed52Seed = 0 := by
  apply original_fixed52_integer_residual_annihilation i hi
  intro m
  rw [packedStarResidual_integer_split, (h m).1, (h m).2]
  norm_num

#print axioms original_fixed52_integer_sums_annihilation

end
end FCP.BFSSFixed52Independent
