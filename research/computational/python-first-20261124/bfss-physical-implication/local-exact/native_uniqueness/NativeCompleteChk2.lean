import NativeCompleteDefs

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FCP.NativeCompleteChk2
open FCP.NativeComplete

theorem chk : checkHints 15880 (Echunk 1024 512) = true := by decide +kernel

#print axioms chk

end FCP.NativeCompleteChk2
