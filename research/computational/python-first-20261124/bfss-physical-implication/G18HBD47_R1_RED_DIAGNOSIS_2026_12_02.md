# G18HBD47 R1 RED diagnosis

[Run #47047833593, attempt 1](https://github.com/etblink/math/actions/runs/47047833593) tested `66dbd26487476b4b3702555e4f1cd522d78224f7` on `etblink/math:main`. All 538 frozen pins passed and Lake completed all 9,351 dependency jobs.

The native translation identity elaborated, and the fixedness root reported exactly `propext`, `Classical.choice`, and `Quot.sound`. At line 118, Lean could not infer the constant scalar and measure in the integrability proof for a scaled orbit term. The provisional covariance report contained `sorryAx`. Native compilation exited 1, and the independent actual-charge consumer was skipped.

R2 applies the pinned `Integrable.smul` lemma with the explicit complex spin coefficient to the previously established integrability of the orbit under `pairedRotationHaar`.

| Evidence | Exact locator |
| --- | --- |
| Native source | Git blob `db144196f5f10a1407747e23c2376489537cc71c` |
| Independent consumer | Git blob `613f907d4e520a59614caff2bf7a44a5efa48f82` |
| Workflow | Git blob `16f79c8ec07931d634b1aaa058e88ab4900bf716` |
| [G18HBD47_R1_DEPENDENCIES_47047833593.zip](run-evidence/G18HBD47_R1_DEPENDENCIES_47047833593.zip) | GitHub artifact 15693122126, 47,208 bytes, 9 entries. SHA-256 `612efd01933a987da327d252989bff7b9daa64e553be465f4db13899b3768c01` |
| [G18HBD47_R1_RED_47047833593.zip](run-evidence/G18HBD47_R1_RED_47047833593.zip) | GitHub artifact 15693132015, 48,191 bytes, 11 entries. SHA-256 `c3952b056be5d02bd2d3584602237bae708008909289b250cdef72a47950a91b` |
| [Decoded original Actions log](G18HBD47_R1_original_job_144051950278.log) | Git blob `1e6b6ff71ee97c396c86101c142e8b7aac7590af` |

Both original ZIPs match the recorded digests and sizes, passed entry integrity checks, and contain the exact tested-blob manifests.
