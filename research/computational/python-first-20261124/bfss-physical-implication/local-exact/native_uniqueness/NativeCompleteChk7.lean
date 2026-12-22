import NativeCompleteDefs

set_option autoImplicit false
set_option maxRecDepth 100000

namespace FCP.NativeCompleteChk7
open FCP.NativeComplete

theorem chk : checkHints 75820 (Echunk 3584 512) = true := by decide +kernel

#print axioms chk

end FCP.NativeCompleteChk7
