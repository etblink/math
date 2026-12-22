import NativeCompleteDefs

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FCP.NativeCompleteChk5
open FCP.NativeComplete

theorem chk : checkHints 51844 (Echunk 2560 512) = true := by decide +kernel

#print axioms chk

end FCP.NativeCompleteChk5
