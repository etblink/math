import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52Bucket0Real7
import diagnostics.BFSSFixed52OutputBucketAudit

/-! Independently check the materialized complete real bucket, then transport
the exact Boolean result to the original source and residual. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSFixed52
open FCP.BFSSFixed52.Bucket0Real7

theorem literal_bucket0_real7_zero :
    SparseAccumulator.sortedZero literalRows = true := by
  decide +kernel

#print axioms literal_bucket0_real7_zero

theorem source_bucket0_real7_zero : bucketSortedZero 0 7 phaseReal = true := by
  unfold bucketSortedZero
  rw [bucket0Real7_source]
  exact literal_bucket0_real7_zero

#print axioms source_bucket0_real7_zero

attribute [local irreducible] blockCheck bucketSortedZero forwardReal

theorem source_bucket0_real7 (m : Occupation) (hm : occupationBlock m = 0)
    (hcheck : ∀ b : Fin 256, blockCheck b.val = true) :
    forwardReal 7 m = 0 := by
  unfold forwardReal
  exact bucketSortedZero_sound 0 7 phaseReal source_bucket0_real7_zero m hm
    (fun c => (blockCheck_sound c.val (hcheck c)).2)

#print axioms source_bucket0_real7

end FCP.BFSSFixed52Independent
