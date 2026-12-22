import NativeCompleteDefs

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FCP.NativeCompleteChk4
open FCP.NativeComplete

theorem chk : checkHints 39856 (Echunk 2048 512) = true := by decide +kernel

#print axioms chk

end FCP.NativeCompleteChk4
