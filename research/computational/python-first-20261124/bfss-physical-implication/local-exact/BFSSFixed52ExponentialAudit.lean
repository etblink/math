import diagnostics.BFSSFixed52GlobalAudit
import diagnostics.BFSSFixed52ExponentialFixed

/-! Unconditional fixedness of the original frozen seed, consuming AJ. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18G
open FCP.BFSSFixed52Exponential

attribute [local irreducible] pairedAlgebraData originalFixed52Seed

theorem original_fixed52_planeUnitary_fixed (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) :
    (planeUnitary pairedAlgebraData i t : Op) originalFixed52Seed = originalFixed52Seed :=
  planeUnitary_fixed_of_annihilation pairedAlgebraData i t originalFixed52Seed
    (original_fixed52_unconditional_annihilation i hi)

#print axioms original_fixed52_planeUnitary_fixed

theorem original_fixed52_nonzero_all_angle_fixed :
    originalFixed52Seed ≠ 0 ∧
      ∀ (i : SpaceIndex), i ≠ 8 → ∀ t : ℝ,
        (planeUnitary pairedAlgebraData i t : Op) originalFixed52Seed = originalFixed52Seed :=
  ⟨original_fixed52_nonzero_annihilation.1, original_fixed52_planeUnitary_fixed⟩

#print axioms original_fixed52_nonzero_all_angle_fixed

end
end FCP.BFSSFixed52Independent
