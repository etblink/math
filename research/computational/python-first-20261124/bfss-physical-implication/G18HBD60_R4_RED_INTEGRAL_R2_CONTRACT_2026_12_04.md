# G18HBD60 integrated diagonal pairing

December 4, 2026 Pacific. [Run 47468758343](https://github.com/etblink/math/actions/runs/47468758343), attempt 1, job 145511946525, tested `dd638df18331ab24cd958143f416268f10cdef37`. The run retains its **R4 RED** label.

Preflight and 9,112 dependency jobs completed. The first Lean error occurred at line 72 of the native source: the `rw [integral_add ...]` in `integral_realMass_add` could not match the integral under `Complex.re`, although both sides displayed the same integral. The native job later received a runner shutdown signal and exited 143. The independent consumer and final evidence upload were skipped. The run does not establish a disposition for the downstream theorem by itself.

The original dependency ZIP was downloaded, matched to the provider size and SHA-256, and checked for ZIP integrity. [Dependency archive](run-evidence/G18HBD60_R4_DEPENDENCIES_47468758343.zip), artifact 15910967622, 15,831 bytes, SHA-256 `e93e4b06fe9d4ed1eb28640649b70ba532a35c4b345f9bb89e265e64859b2f59`.

## Integral R2 candidate

This is a retry of the same integrated diagonal equality under the pointwise generator premise. The scalar helper explicitly types the complex mass function and its integral-addition equality, then transports that equality through `Complex.re`. It also types the real-mass coercion and scaling steps separately. The original source theorem supplies the qualified R3 pointwise equality, cutoff integrability, and the reciprocal norm identity to that helper. The paired consumer uses equality transport to check the cutoff subtraction in the original Hilbert pairing.

| Item | Git blob |
| --- | --- |
| Integral R2 source | `2d95464d5cf64201ffe27b0484e8f0575bc8966a` |
| Independent paired consumer | `d4994f519c84984888e163d9c326f7a578c4e16c` |
| Qualified pointwise donor | `bc029b590bd9e5157a3a8276d2fc9193bb7960b9` |

Integral R2 is staged pending strict qualification under the same native time limit. Its scope remains the integrated diagonal pairing conditional on the stated generator identity. The mixed Hardy estimate remains a separate obligation.
