import NativeCertData
import NativeHintData
import NativeCompute

/-! LOCAL CANDIDATE (not staged, not qualified). Definitions for the completeness check (see `NativeComplete`).

`inZ s` is `tabL lo + tabH hi = laneTarget` for the 12-bit halves `lo, hi` of `s`. So the zero-weight states are
exactly `lo + 4096 hi` with `hi` in the bucket of high halves whose table value is `laneTarget - tabL lo`. -/
set_option autoImplicit false
set_option maxRecDepth 100000

namespace FCP.NativeComplete
open FCP.NativeExact FCP.NativeCompute FCP.NativeCertData FCP.NativeHintData

def bucketOf (k : ℕ) : List ℕ := ((buckets.find? fun b => b.1 == k).map Prod.snd).getD []

/-- The enumeration of zero-weight states with low half in `[a, a + w)`. -/
def Echunk (a w : ℕ) : List ℕ :=
  (List.range' a w).flatMap fun lo => (bucketOf (FCP.NativeInZData.laneTarget - tabL lo)).map fun hi => lo + 4096 * hi

/-- Kernel check: element `t` of the list is the state of record `hint t`. -/
def checkHints : ℕ → List ℕ → Bool
  | _, [] => true
  | t, e :: es => (hint t < n && (recAt cert n (hint t)).st == e) && checkHints (t + 1) es

end FCP.NativeComplete
