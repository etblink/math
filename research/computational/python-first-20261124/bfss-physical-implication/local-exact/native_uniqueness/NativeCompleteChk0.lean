import NativeCompleteDefs

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FCP.NativeCompleteChk0
open FCP.NativeComplete

theorem chk : checkHints 0 (Echunk 0 512) = true := by decide +kernel

#print axioms chk

end FCP.NativeCompleteChk0
