import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52SparseSupport
import diagnostics.BFSSFixed52IntegerResidualAudit

/-! Restrict the original annihilation obligation to the generated support. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18G

attribute [local irreducible] pairedAlgebraData planeOutputSupport residualReal residualImag

theorem original_fixed52_support_annihilation (i : SpaceIndex) (hi : i ≠ 8)
    (h : ∀ m : Fin (2 ^ 24), m.val ∈ planeOutputSupport i →
      residualReal (fun a => seedCoefficient a.val) i m = 0 ∧
      residualImag (fun a => seedCoefficient a.val) i m = 0) :
    planeK pairedAlgebraData i originalFixed52Seed = 0 := by
  apply original_fixed52_integer_sums_annihilation i hi
  intro m
  by_cases hm : m.val ∈ planeOutputSupport i
  · exact h m hm
  · exact residual_zero_outside_support i m hm

#print axioms original_fixed52_support_annihilation

end
end FCP.BFSSFixed52Independent
