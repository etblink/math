import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ByteP4B000
import diagnostics.BFSSFixed52Bucket0Imag0Audit

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent.ByteP4B000
open FCP.BFSSFixed52

theorem byte_zero :
    SparseAccumulator.sortedZero FCP.BFSSFixed52.ByteP4B000.byteRows = true := by
  decide +kernel

#print axioms byte_zero

theorem source_zero : bucketSortedZero 0 4 phaseReal = true := by
  unfold bucketSortedZero
  rw [FCP.BFSSFixed52.ByteP4B000.bucket_source]
  exact byte_zero

#print axioms source_zero

theorem active_zero : bucketSortedZero 0 4 (activePhase 4) = true :=
  source_zero

#print axioms active_zero

end FCP.BFSSFixed52Independent.ByteP4B000
