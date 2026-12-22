import NativeCompleteDefs

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FCP.NativeCompleteBuckets1
open FCP.NativeComplete FCP.NativeCompute

theorem bk : ∀ h < 512, 512 + h ∈ bucketOf (tabH (512 + h)) := by decide +kernel

#print axioms bk

end FCP.NativeCompleteBuckets1
