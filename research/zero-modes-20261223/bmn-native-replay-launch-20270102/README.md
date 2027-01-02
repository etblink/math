# G18HBD19 source replay launch

Parent 84692cdd9e50adb42ab2be0216e9100ac3f37a09. All 132 project sources in the dependency cone of
P3AuxHardyG18HBD19PairedChargeCovariance were retrieved from
37a740297b4384a8d01ec8803aec9baa5f005786 and their Git blob hashes verified.
The previously published closure.json (bmn-native-mass-20270102) also
contains two modules downstream of this endpoint; the script selects the
132-module cone only. Source materialization is local, not a new source
snapshot. All inputs remain pinned in the earlier manifest.

Run native_resume.py from the materialized Lean source directory, with
../checkpoint/closure.json matching the earlier manifest and the pinned Lean
and Mathlib cache on PATH/LEAN_PATH. It verifies all source hashes before
building, uses two tasks with -j 1 each, and records checker results and
object digests. It starts with no accepted receipt and will replay Core from
the byte-exact source even though the native mass prototype already
compiled against the original Core. A resume accepts a prior successful
receipt only if the corresponding object digest still matches. If a
prerequisite is lost, it is rebuilt and checked.

The process was launched and recorded "verified 132 source blobs" and
"resumed 0 checked modules". No completion of this large replay is asserted
here. After a full success, replay the NativeMass and NativeCoreTransport
modules and test the PairedMassConsumer.lean.txt candidate as a Lean source.
Worker lifetime is not guaranteed; retain receipts and logs if available.
No qualification workflow was requested or run.
