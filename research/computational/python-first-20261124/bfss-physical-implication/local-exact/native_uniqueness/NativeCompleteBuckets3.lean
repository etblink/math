import NativeCompleteDefs

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FCP.NativeCompleteBuckets3
open FCP.NativeComplete FCP.NativeCompute

theorem bk : ∀ h < 512, 1536 + h ∈ bucketOf (tabH (1536 + h)) := by decide +kernel

#print axioms bk

end FCP.NativeCompleteBuckets3
