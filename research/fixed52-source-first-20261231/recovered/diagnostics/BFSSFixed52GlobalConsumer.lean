import diagnostics.BFSSFixed52GlobalAudit

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSFixed52
open FCP.BFSSP3AuxHardyG18G

attribute [local irreducible] pairedAlgebraData
theorem original_fixed52_global_consumer :
    ∃ psi : Fermion 2, psi ≠ 0 ∧
      ∀ i : SpaceIndex, i ≠ 8 → planeK pairedAlgebraData i psi = 0 :=
  ⟨originalFixed52Seed, original_fixed52_nonzero_annihilation⟩
#print axioms original_fixed52_global_consumer

end
end FCP.BFSSFixed52Independent
