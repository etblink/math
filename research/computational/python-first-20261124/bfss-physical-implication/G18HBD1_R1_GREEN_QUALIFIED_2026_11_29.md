# G18HBD1 R1 strict GREEN

November 29, 2026 Pacific. [Run #46344069583](https://github.com/etblink/math/actions/runs/46344069583), job `141602173937`, tested main candidate `36bab72de9e8968d2947f908946b8c8dc0e8fb6d`. The 24-pin frozen preflight passed. The native source build completed in 9,037 jobs under Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The independently importing paired consumer passed, and the workflow emitted `BFSS_G18HBD1_SOURCE_INDEPENDENT_STRICT_GREEN`.

| Audited root | Source scope |
|---|---|
| `FCP.BFSSP3AuxHardyG18HBD1.native_scale_real_column` | Converts and scales a real coefficient column on the native `Fermion 2` operator carrier. |
| `FCP.BFSSP3AuxHardyG18HBD1.scaled_plane_commutator` | Specializes to the original plane generator, real coefficient matrix and normalized Majoranas for the given angle. |
| `FCP.BFSSP3AuxHardyG18HBD1Independent.paired_plane_intertwine` | Applies D0 on the original paired SU(2) data with the scaled commutator premise discharged. |

All three roots report exactly `propext`, `Classical.choice`, and `Quot.sound`. The native and independent logs contain no `sorryAx`.

The [original evidence ZIP](https://github.com/etblink/math/actions/runs/46344069583/artifacts/15343464479) has 19,728 bytes and SHA-256 `72e7b2b6d8d0f44c1851d80ea0d499f3159bb83a8a96ba207908b6f98bc3bf1c`. Its ten CRCs passed. The tested commit and the source, consumer and workflow blobs in the archive match the exact candidate. Those three blobs are `49a67611c63b955ffababe188cbafa3792f8d576`, `ae3aa9ed9d2c484f6801dfa855136a3b91ecfa92` and `1772142dab5379d2bea8af3442cf3c1e653df0a1`. The [full job transcript](G18HBD1_R1_original_job_141602173937.log) is retained as Git blob `994044e4579efc4155e2306c1b3d865b4e228553`.

The [candidate contract](G18HBD1_ORIGINAL_SCALED_COMMUTATOR_CONTRACT_2026_11_29.md) closes the scaled commutator premise used by [D0](G18HBD0_R1_GREEN_QUALIFIED_2026_11_29.md). For the next source join, right-multiply the paired intertwiner by the adjoint of the plane unitary and use the unitary identity. The charge and graph-domain covariance, compact reduction, closed-domain Hardy estimate and native literal trial certificate remain open. The earlier [G18HB stop](G18HB_R6_RED_ARCHITECTURE_STOP_2026_11_29.md) retains its RED evidence.
