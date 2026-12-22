import NativeCompleteDefs

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FCP.NativeCompleteBuckets7
open FCP.NativeComplete FCP.NativeCompute

theorem bk : ∀ h < 512, 3584 + h ∈ bucketOf (tabH (3584 + h)) := by decide +kernel

#print axioms bk

end FCP.NativeCompleteBuckets7
