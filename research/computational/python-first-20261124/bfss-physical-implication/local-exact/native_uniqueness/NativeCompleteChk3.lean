import NativeCompleteDefs

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FCP.NativeCompleteChk3
open FCP.NativeComplete

theorem chk : checkHints 27868 (Echunk 1536 512) = true := by decide +kernel

#print axioms chk

end FCP.NativeCompleteChk3
