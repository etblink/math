# G18HBD49 R1 RED diagnosis

[Run #47069291539, attempt 1](https://github.com/etblink/math/actions/runs/47069291539/job/144124286435) tested `ab0f0105e27589cc2ddb075c4e39a5a60f6c3fe4` on `etblink/math:main`. All 555 frozen pins passed, and Lake completed 9,353 dependency jobs.

The native module exited 1. Two terms exceeded the default 200,000-heartbeat limit during weak-head normalization. The first composed the orbital isometry with the ambient product projection at line 56. The second built the rotation slice of the joint orbit at line 102. At line 77, Lean distributed the evaluation map over the finite sum and scalar multiples, then left its pointwise evaluation unresolved. Both provisional native axiom reports contained `sorryAx`. The independent consumer was skipped.

R2 types the projection and slice before applying continuity composition, closes the evaluation identity by definitional equality, and types the integration operator before composing the L¹ maps. Both affected declarations have a local 600,000-heartbeat budget. The 150-second native timeout, three proof roots, independent source and mathematical statements carry forward.

| Evidence | Exact locator |
| --- | --- |
| Native source | Git blob `36da199408475729599cf2c2e1222b6ca667d523` |
| Independent consumer | Git blob `c84be788f92d8eff44ac4745df1a849cafe480fa` |
| Workflow | Git blob `fefc325a9aca8a4606ffcde02a28c85d42dbcc4c` |
| [R1 contract](G18HBD49_POINTWISE_HAAR_AVERAGE_CONTRACT_2026_12_03.md) | Git blob `7674066efe8d3a3b3d4162bdc836e1b6d448fe4d` |
| [Original dependency checkpoint](run-evidence/G18HBD49_R1_DEPENDENCIES_47069291539.zip) | GitHub artifact 15704750088, 47,725 bytes, 9 entries. SHA-256 `57f3cb4a826f7a354e43dd3dd027c92133292d10842b9f0782669d4750219084` |
| [Original RED archive](run-evidence/G18HBD49_R1_RED_47069291539.zip) | GitHub artifact 15704650286, 48,887 bytes, 11 entries. SHA-256 `1e5c04a50d7b199d338be8912e0960b50300b2deaeff3f742e2b37eff5873b85` |
| [Decoded original Actions log](G18HBD49_R1_original_job_144124286435.log) | Git blob `b93e81c928d85862d99f4906ca659fa5a26d51b9` |

Both ZIPs match GitHub's sizes and SHA-256 digests, pass archive integrity checks, and contain the exact tested-source manifest.
