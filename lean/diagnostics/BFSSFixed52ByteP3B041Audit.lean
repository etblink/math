import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ByteP3B041
import diagnostics.BFSSFixed52Bucket0Imag0Audit

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52Independent.ByteP3B041
open FCP.BFSSFixed52

theorem byte_zero :
    SparseAccumulator.sortedZero FCP.BFSSFixed52.ByteP3B041.byteRows = true := by
  decide +kernel

#print axioms byte_zero

theorem source_zero : bucketSortedZero 41 3 phaseReal = true := by
  unfold bucketSortedZero
  rw [FCP.BFSSFixed52.ByteP3B041.bucket_source]
  exact byte_zero

#print axioms source_zero

theorem active_zero : bucketSortedZero 41 3 (activePhase 3) = true :=
  source_zero

#print axioms active_zero

end FCP.BFSSFixed52Independent.ByteP3B041
