import NativeCompleteDefs

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FCP.NativeCompleteBuckets4
open FCP.NativeComplete FCP.NativeCompute

theorem bk : ∀ h < 512, 2048 + h ∈ bucketOf (tabH (2048 + h)) := by decide +kernel

#print axioms bk

end FCP.NativeCompleteBuckets4
