import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52CompactP1B000
import diagnostics.BFSSFixed52Bucket0Imag0Audit

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent.CompactP1B000
open FCP.BFSSFixed52

theorem compact_zero :
    SparseAccumulator.sortedZero FCP.BFSSFixed52.CompactP1B000.compactRows = true := by
  decide +kernel

#print axioms compact_zero

theorem source_zero : bucketSortedZero 0 1 phaseImag = true := by
  unfold bucketSortedZero
  rw [FCP.BFSSFixed52.CompactP1B000.bucket_source]
  exact compact_zero

#print axioms source_zero

theorem active_zero : bucketSortedZero 0 1 (activePhase 1) = true :=
  source_zero

#print axioms active_zero

end FCP.BFSSFixed52Independent.CompactP1B000
