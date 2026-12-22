import NativeCompleteBuckets0
import NativeCompleteBuckets1
import NativeCompleteBuckets2
import NativeCompleteBuckets3
import NativeCompleteBuckets4
import NativeCompleteBuckets5
import NativeCompleteBuckets6
import NativeCompleteBuckets7
import NativeCompleteChk0
import NativeCompleteChk1
import NativeCompleteChk2
import NativeCompleteChk3
import NativeCompleteChk4
import NativeCompleteChk5
import NativeCompleteChk6
import NativeCompleteChk7

/-! LOCAL CANDIDATE (not staged, not qualified). Completeness: every zero-weight state is a certificate unknown.

`inZ s` is `tabL lo + tabH hi = laneTarget` for the 12-bit halves of `s`, so a zero-weight state is
`lo + 4096 hi` with `hi` in the bucket of high halves whose table value is `laneTarget - tabL lo`. The kernel
checks that every high half lies in the bucket of its own table value (`NativeCompleteBuckets0..7`) and that the
`t`-th element of the bucket enumeration is the state of record `hint t` (`NativeCompleteChk0..7`). No state
range of size `2^24` is enumerated. -/
set_option autoImplicit false
set_option maxRecDepth 100000

namespace FCP.NativeComplete
open FCP.NativeExact FCP.NativeCompute FCP.NativeCertData FCP.NativeHintData

theorem checkHints_mem : ∀ (es : List ℕ) (t : ℕ), checkHints t es = true →
    ∀ e ∈ es, ∃ j < n, (recAt cert n j).st = e
  | [], _, _, e, he => by simp at he
  | x :: es, t, h, e, he => by
    unfold checkHints at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hint t, h.1.1, h.1.2⟩
    · exact checkHints_mem es (t + 1) h.2 e he

theorem bucket_mem (hi : ℕ) (h : hi < 4096) : hi ∈ bucketOf (tabH hi) := by
  rcases (by omega : hi / 512 = 0 ∨ hi / 512 = 1 ∨ hi / 512 = 2 ∨ hi / 512 = 3 ∨ hi / 512 = 4 ∨ hi / 512 = 5 ∨
      hi / 512 = 6 ∨ hi / 512 = 7) with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
  · exact FCP.NativeCompleteBuckets0.bk (hi - 0) (by omega) |> fun h => by rwa [show 0 + (hi - 0) = hi by omega] at h
  · exact FCP.NativeCompleteBuckets1.bk (hi - 512) (by omega) |> fun h => by rwa [show 512 + (hi - 512) = hi by omega] at h
  · exact FCP.NativeCompleteBuckets2.bk (hi - 1024) (by omega) |> fun h => by rwa [show 1024 + (hi - 1024) = hi by omega] at h
  · exact FCP.NativeCompleteBuckets3.bk (hi - 1536) (by omega) |> fun h => by rwa [show 1536 + (hi - 1536) = hi by omega] at h
  · exact FCP.NativeCompleteBuckets4.bk (hi - 2048) (by omega) |> fun h => by rwa [show 2048 + (hi - 2048) = hi by omega] at h
  · exact FCP.NativeCompleteBuckets5.bk (hi - 2560) (by omega) |> fun h => by rwa [show 2560 + (hi - 2560) = hi by omega] at h
  · exact FCP.NativeCompleteBuckets6.bk (hi - 3072) (by omega) |> fun h => by rwa [show 3072 + (hi - 3072) = hi by omega] at h
  · exact FCP.NativeCompleteBuckets7.bk (hi - 3584) (by omega) |> fun h => by rwa [show 3584 + (hi - 3584) = hi by omega] at h

/-- Every zero-weight state is the state of some certificate unknown. -/
theorem complete (s : ℕ) (hs : s < 2 ^ 24) (hz : inZ s = true) : ∃ j < n, (recAt cert n j).st = s := by
  have hlo : s % 4096 < 4096 := Nat.mod_lt _ (by norm_num)
  have hhi : s >>> 12 < 4096 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hsplit : s = s % 4096 + 4096 * (s >>> 12) := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hz' : tabL (s % 4096) + tabH (s >>> 12) = FCP.NativeInZData.laneTarget := by
    simpa [inZ] using hz
  have hkey : FCP.NativeInZData.laneTarget - tabL (s % 4096) = tabH (s >>> 12) := by omega
  have hb : s >>> 12 ∈ bucketOf (FCP.NativeInZData.laneTarget - tabL (s % 4096)) := by
    rw [hkey]; exact bucket_mem _ hhi
  have hmem : ∀ a, a ≤ s % 4096 → s % 4096 < a + 512 → s ∈ Echunk a 512 := by
    intro a h1 h2
    simp only [Echunk, List.mem_flatMap, List.mem_range', List.mem_map]
    exact ⟨s % 4096, ⟨s % 4096 - a, by omega, by omega⟩, s >>> 12, hb, hsplit.symm⟩
  rcases (by omega : s % 4096 / 512 = 0 ∨ s % 4096 / 512 = 1 ∨ s % 4096 / 512 = 2 ∨ s % 4096 / 512 = 3 ∨
      s % 4096 / 512 = 4 ∨ s % 4096 / 512 = 5 ∨ s % 4096 / 512 = 6 ∨ s % 4096 / 512 = 7)
    with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
  · exact checkHints_mem _ _ FCP.NativeCompleteChk0.chk s (hmem 0 (by omega) (by omega))
  · exact checkHints_mem _ _ FCP.NativeCompleteChk1.chk s (hmem 512 (by omega) (by omega))
  · exact checkHints_mem _ _ FCP.NativeCompleteChk2.chk s (hmem 1024 (by omega) (by omega))
  · exact checkHints_mem _ _ FCP.NativeCompleteChk3.chk s (hmem 1536 (by omega) (by omega))
  · exact checkHints_mem _ _ FCP.NativeCompleteChk4.chk s (hmem 2048 (by omega) (by omega))
  · exact checkHints_mem _ _ FCP.NativeCompleteChk5.chk s (hmem 2560 (by omega) (by omega))
  · exact checkHints_mem _ _ FCP.NativeCompleteChk6.chk s (hmem 3072 (by omega) (by omega))
  · exact checkHints_mem _ _ FCP.NativeCompleteChk7.chk s (hmem 3584 (by omega) (by omega))

#print axioms complete

end FCP.NativeComplete
