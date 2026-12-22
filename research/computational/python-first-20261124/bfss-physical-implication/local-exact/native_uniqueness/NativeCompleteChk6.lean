import NativeCompleteDefs

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FCP.NativeCompleteChk6
open FCP.NativeComplete

theorem chk : checkHints 63832 (Echunk 3072 512) = true := by decide +kernel

#print axioms chk

end FCP.NativeCompleteChk6
