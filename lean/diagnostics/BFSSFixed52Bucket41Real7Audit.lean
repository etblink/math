import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.Fixed52Bucket41Pilot.All
import diagnostics.BFSSFixed52Bucket0Imag0Audit

/-! Independent maximal-bucket cancellation and original residual transfer. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSFixed52

theorem literal_bucket41_real7_zero :
    SparseAccumulator.sortedZero Bucket41Real7.literalRows = true := by
  decide +kernel

#print axioms literal_bucket41_real7_zero

theorem source_bucket41_real7_zero : bucketSortedZero 41 7 phaseReal = true := by
  unfold bucketSortedZero
  rw [Bucket41Real7.bucket41Real7_source]
  exact literal_bucket41_real7_zero

#print axioms source_bucket41_real7_zero

attribute [local irreducible] blockCheck bucketSortedZero forwardReal

theorem source_bucket41_real7 (m : Occupation) (hm : occupationBlock m = 41)
    (hcheck : ∀ b : Fin 256, blockCheck b.val = true) :
    forwardReal 7 m = 0 := by
  unfold forwardReal
  exact bucketSortedZero_sound 41 7 phaseReal source_bucket41_real7_zero m hm
    (fun c => (blockCheck_sound c.val (hcheck c)).2)

#print axioms source_bucket41_real7

end FCP.BFSSFixed52Independent
