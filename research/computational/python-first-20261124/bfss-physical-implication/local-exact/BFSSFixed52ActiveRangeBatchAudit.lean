import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ActiveRange
import diagnostics.BFSSFixed52Bucket0Imag0Audit
import diagnostics.Fixed52Generated.P0B042Audit
import diagnostics.Fixed52Generated.P0B043Audit
import diagnostics.Fixed52Generated.P2B042Audit
import diagnostics.Fixed52Generated.P2B043Audit

/-! Independent interval assembly from the actual generated active-zero roots. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSFixed52
open FCP.BFSSP3AuxHardyG18G

attribute [local irreducible] pairedAlgebraData blockCheck bucketSortedZero

theorem active_plane0_range42_44 : ActiveBucketRange 0 42 44 := by
  have h42 : ActiveBucketRange 0 42 43 :=
    activeBucketRange_single 0 (42 : Fin 256) Generated.P0B042.active_zero
  have h43 : ActiveBucketRange 0 43 44 :=
    activeBucketRange_single 0 (43 : Fin 256) Generated.P0B043.active_zero
  exact activeBucketRange_join 0 42 43 44 h42 h43

#print axioms active_plane0_range42_44

theorem active_plane2_range42_44 : ActiveBucketRange 2 42 44 := by
  have h42 : ActiveBucketRange 2 42 43 :=
    activeBucketRange_single 2 (42 : Fin 256) Generated.P2B042.active_zero
  have h43 : ActiveBucketRange 2 43 44 :=
    activeBucketRange_single 2 (43 : Fin 256) Generated.P2B043.active_zero
  exact activeBucketRange_join 2 42 43 44 h42 h43

#print axioms active_plane2_range42_44

theorem original_fixed52_active_range_annihilation (i : SpaceIndex) (hi : i ≠ 8)
    (hcheck : ∀ b : Fin 256, blockCheck b.val = true)
    (h : ActiveBucketRange i 0 256) :
    planeK pairedAlgebraData i originalFixed52Seed = 0 :=
  original_fixed52_active_bucket_annihilation i hi hcheck (activeBucketRange_all i h)

#print axioms original_fixed52_active_range_annihilation

end
end FCP.BFSSFixed52Independent
