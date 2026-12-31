import diagnostics.BFSSFixed52GlobalPlane0
import diagnostics.BFSSFixed52GlobalPlane1
import diagnostics.BFSSFixed52GlobalPlane2
import diagnostics.BFSSFixed52GlobalPlane3
import diagnostics.BFSSFixed52GlobalPlane4
import diagnostics.BFSSFixed52GlobalPlane5
import diagnostics.BFSSFixed52GlobalPlane6
import diagnostics.BFSSFixed52GlobalPlane7
import diagnostics.Fixed52BlockChecks.All
import diagnostics.BFSSFixed52Bucket0Imag0Audit

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSFixed52
open FCP.BFSSP3AuxHardyG18G

attribute [local irreducible] pairedAlgebraData blockCheck bucketSortedZero
theorem original_fixed52_global_active_range (i : SpaceIndex) (hi : i ≠ 8) :
    ActiveBucketRange i 0 256 := by
  fin_cases i
  · exact global_plane0_range0_256
  · exact global_plane1_range0_256
  · exact global_plane2_range0_256
  · exact global_plane3_range0_256
  · exact global_plane4_range0_256
  · exact global_plane5_range0_256
  · exact global_plane6_range0_256
  · exact global_plane7_range0_256
  · exact False.elim (hi rfl)
#print axioms original_fixed52_global_active_range

theorem original_fixed52_unconditional_annihilation (i : SpaceIndex) (hi : i ≠ 8) :
    planeK pairedAlgebraData i originalFixed52Seed = 0 :=
  original_fixed52_active_bucket_annihilation i hi BlockChecks.all_blocks_checked
    (activeBucketRange_all i (original_fixed52_global_active_range i hi))
#print axioms original_fixed52_unconditional_annihilation

theorem original_fixed52_nonzero_annihilation :
    originalFixed52Seed ≠ 0 ∧
      ∀ i : SpaceIndex, i ≠ 8 → planeK pairedAlgebraData i originalFixed52Seed = 0 :=
  ⟨original_fixed52_seed_ne_zero, original_fixed52_unconditional_annihilation⟩
#print axioms original_fixed52_nonzero_annihilation

end
end FCP.BFSSFixed52Independent
