import NativeCompleteDefs

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FCP.NativeCompleteBuckets6
open FCP.NativeComplete FCP.NativeCompute

theorem bk : ∀ h < 512, 3072 + h ∈ bucketOf (tabH (3072 + h)) := by decide +kernel

#print axioms bk

end FCP.NativeCompleteBuckets6
