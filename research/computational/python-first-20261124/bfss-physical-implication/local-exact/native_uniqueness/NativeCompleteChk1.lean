import NativeCompleteDefs

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FCP.NativeCompleteChk1
open FCP.NativeComplete

theorem chk : checkHints 3892 (Echunk 512 512) = true := by decide +kernel

#print axioms chk

end FCP.NativeCompleteChk1
