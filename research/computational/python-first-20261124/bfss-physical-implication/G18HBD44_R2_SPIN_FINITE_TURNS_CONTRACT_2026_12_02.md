# G18HBD44 R2 spin half- and quarter-turn candidate

**STAGED_UNTESTED.** The reviewed parent is `9d29d66212dc9398c75b04302ea15f23fa416d41` on `etblink/math:main`.

The [R1 diagnosis](G18HBD44_R1_RED_DIAGNOSIS_2026_12_02.md) records a Lean 4.34.1 deprecation error after both native proof roots emitted axiom reports. The independent consumer was skipped. R2 replaces `if_neg hi` with the supported `ite_eq_right hi` in the native quarter-turn proof and the independent quarter-turn proof.

The [R1 contract](G18HBD44_SPIN_FINITE_TURNS_CONTRACT_2026_12_02.md) specifies the existing half- and positive quarter-turn identities, the source bivector and generator normalization, and the original paired SU(2) consumer. R2 checks those same statements with the pinned toolchain, strict warnings and all four axiom reports. The manual workflow checks 500 frozen blob pins, including the original RED evidence.

The orbital identification and smooth-column graph approximants remain open.
