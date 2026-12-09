import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ActiveRange
import diagnostics.BFSSFixed52Bucket0Imag0Audit
import diagnostics.Fixed52Generated.P0R000Range
import diagnostics.Fixed52Generated.P0R004Range
import diagnostics.Fixed52Generated.P1R000Range
import diagnostics.Fixed52Generated.P1R004Range
import diagnostics.Fixed52Generated.P2R000Range
import diagnostics.Fixed52Generated.P2R004Range
import diagnostics.Fixed52Generated.P3R000Range
import diagnostics.Fixed52Generated.P3R004Range
import diagnostics.Fixed52Generated.P4R000Range
import diagnostics.Fixed52Generated.P4R004Range
import diagnostics.Fixed52Generated.P5R000Range
import diagnostics.Fixed52Generated.P5R004Range
import diagnostics.Fixed52Generated.P6R000Range
import diagnostics.Fixed52Generated.P6R004Range
import diagnostics.Fixed52Generated.P7R000Range
import diagnostics.Fixed52Generated.P7R004Range

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
noncomputable section
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSFixed52
open FCP.BFSSP3AuxHardyG18G

theorem cross_shard_plane0_range0_8 : ActiveBucketRange 0 0 8 :=
  activeBucketRange_join 0 0 4 8
    FCP.BFSSFixed52Independent.Generated.P0R000.range_zero FCP.BFSSFixed52Independent.Generated.P0R004.range_zero

#print axioms cross_shard_plane0_range0_8

theorem cross_shard_plane1_range0_8 : ActiveBucketRange 1 0 8 :=
  activeBucketRange_join 1 0 4 8
    FCP.BFSSFixed52Independent.Generated.P1R000.range_zero FCP.BFSSFixed52Independent.Generated.P1R004.range_zero

#print axioms cross_shard_plane1_range0_8

theorem cross_shard_plane2_range0_8 : ActiveBucketRange 2 0 8 :=
  activeBucketRange_join 2 0 4 8
    FCP.BFSSFixed52Independent.Generated.P2R000.range_zero FCP.BFSSFixed52Independent.Generated.P2R004.range_zero

#print axioms cross_shard_plane2_range0_8

theorem cross_shard_plane3_range0_8 : ActiveBucketRange 3 0 8 :=
  activeBucketRange_join 3 0 4 8
    FCP.BFSSFixed52Independent.Generated.P3R000.range_zero FCP.BFSSFixed52Independent.Generated.P3R004.range_zero

#print axioms cross_shard_plane3_range0_8

theorem cross_shard_plane4_range0_8 : ActiveBucketRange 4 0 8 :=
  activeBucketRange_join 4 0 4 8
    FCP.BFSSFixed52Independent.Generated.P4R000.range_zero FCP.BFSSFixed52Independent.Generated.P4R004.range_zero

#print axioms cross_shard_plane4_range0_8

theorem cross_shard_plane5_range0_8 : ActiveBucketRange 5 0 8 :=
  activeBucketRange_join 5 0 4 8
    FCP.BFSSFixed52Independent.Generated.P5R000.range_zero FCP.BFSSFixed52Independent.Generated.P5R004.range_zero

#print axioms cross_shard_plane5_range0_8

theorem cross_shard_plane6_range0_8 : ActiveBucketRange 6 0 8 :=
  activeBucketRange_join 6 0 4 8
    FCP.BFSSFixed52Independent.Generated.P6R000.range_zero FCP.BFSSFixed52Independent.Generated.P6R004.range_zero

#print axioms cross_shard_plane6_range0_8

theorem cross_shard_plane7_range0_8 : ActiveBucketRange 7 0 8 :=
  activeBucketRange_join 7 0 4 8
    FCP.BFSSFixed52Independent.Generated.P7R000.range_zero FCP.BFSSFixed52Independent.Generated.P7R004.range_zero

#print axioms cross_shard_plane7_range0_8

/-- Exact complete partition, with all 64 shard theorems as premises. -/
theorem activeBucketRange_shards_all (i : SpaceIndex)
    (h : ∀ s : Fin 64, ActiveBucketRange i (4*s.val) (4*s.val+4)) :
    ActiveBucketRange i 0 256 := by
  intro b _ _
  let s : Fin 64 := ⟨b.val / 4, by have hb := b.isLt; omega⟩
  have hlo : 4*s.val ≤ b.val := by
    dsimp [s]
    omega
  have hhi : b.val < 4*s.val+4 := by
    dsimp [s]
    omega
  exact h s b hlo hhi

#print axioms activeBucketRange_shards_all

attribute [local irreducible] pairedAlgebraData blockCheck bucketSortedZero

theorem original_fixed52_shard_annihilation (i : SpaceIndex) (hi : i ≠ 8)
    (hcheck : ∀ b : Fin 256, blockCheck b.val = true)
    (h : ∀ s : Fin 64, ActiveBucketRange i (4*s.val) (4*s.val+4)) :
    planeK pairedAlgebraData i originalFixed52Seed = 0 :=
  original_fixed52_active_bucket_annihilation i hi hcheck
    (activeBucketRange_all i (activeBucketRange_shards_all i h))

#print axioms original_fixed52_shard_annihilation

end
end FCP.BFSSFixed52Independent
