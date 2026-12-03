# G18HBD50 R1 RED diagnosis

[Run #47151728419, attempt 1](https://github.com/etblink/math/actions/runs/47151728419/job/144414725000) tested `2cafd37cc932c9d00d79e99e43ca0469b27acb67` on `etblink/math:main`. All 573 frozen pins passed, and Lake completed 9,354 dependency jobs.

The native module exited 0. Both `pairedSmoothColumnOrbit_coreToL2_integrable` and `pairedSpinColumnAverage_ae_eq_pointwise` reported exactly `propext`, `Classical.choice` and `Quot.sound`. The independent audit checked the compiled module with SHA-256 `1fd3d2291a08059a7233b9b5eabdb6ab7b2cbdbbb3308709e866ac347c4856ff`, then failed at line 23. Field notation on `(Lp.memLp u).congr` unfolded to the underlying inequality and looked for `WithTop.LT.congr`. The provisional independent axiom report contained `sorryAx`, and strict qualification did not run.

R2 uses `(memLp_congr_ae hae).mp (Lp.memLp u)` with an explicit witness type. The native source, all theorem statements and the independent `Lp.ext` argument carry forward.

| Evidence | Exact locator |
| --- | --- |
| Native source | Git blob `3a5fa5cb33ec79871a2f7ad9c29be0993cd7184b` |
| R1 independent consumer | Git blob `d46227a622ea4ac51d55638c4d57e6520bcc63ca` |
| R1 workflow | Git blob `76dcdc32a6b630952ce5b2376f2a88c24d504b58` |
| [R1 contract](G18HBD50_POINTWISE_HAAR_L2_CONTRACT_2026_12_03.md) | Git blob `f54d2df191aa35aff399348e51b959a1a31a4be3` |
| [Original dependency checkpoint](run-evidence/G18HBD50_R1_DEPENDENCIES_47151728419.zip) | GitHub artifact 15752317376, 47,606 bytes, 9 entries. SHA-256 `f7c3e713d12716d2b1c7be1c57760911f35310b422ab5d2044fad890319f780a` |
| [Original RED archive](run-evidence/G18HBD50_R1_RED_47151728419.zip) | GitHub artifact 15752862234, 49,425 bytes, 13 entries. SHA-256 `07f20f3631be27d80cbad7318015d7e655391b8c2015f9e29a6e96f87f1b9c93` |
| [Decoded original Actions log](G18HBD50_R1_original_job_144414725000.log) | Git blob `6e2960beec7a75b3a5ed612896931b5e80e024c1` |

Both ZIPs match the original GitHub digests and sizes, pass archive integrity checks, and contain the exact tested-blob manifest.
