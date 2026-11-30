# G18HBD16 R4 strict qualification

November 30, 2026 Pacific. **GREEN_QUALIFIED.** [Run #46484934573](https://github.com/etblink/math/actions/runs/46484934573) and [job 142081852475](https://github.com/etblink/math/actions/runs/46484934573/job/142081852475) tested main commit `0cf78c2b6a40d16a6b13c8ff0194491093f0fd3c`.

| Check | Result |
| --- | --- |
| Frozen environment | 126 blob pins, Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Native build | All 9,042 jobs passed, including `potential_gammaTwo_contraction` |
| Independent consumer | `paired_potential_gammaTwo_contraction` compiled against the original paired algebra data |
| Axiom reports | Both roots list exactly `propext`, `Classical.choice` and `Quot.sound` |
| Final sentinel | `BFSS_G18HBD16_SOURCE_INDEPENDENT_STRICT_GREEN` |
| Original archive | [Artifact 15409918385](https://github.com/etblink/math/actions/runs/46484934573/artifacts/15409918385), 16,214 bytes, ten CRC-checked entries. [Preserved ZIP](https://chatgpt.com/library?file_id=libfile_6ef94fec996481918bcfd1bd02502e96&account_id=personal). |
| SHA-256 | `66aaff047ea3ca286eb1b29940643fdd70646b230d03cd2413bb3419427d68d1` |
| Original job transcript | [Decoded job log](G18HBD16_R4_original_job_142081852475.log), Git blob `ccf2857f5cb1a70b98866d5df486d3591777b64d` |

The tested source, consumer and workflow blobs are `e23c92f044d9d263fa048ec1173ff19522be7a70`, `520b7e809380153ad1727820e8440ac07af4abe8` and `4ac857930199ec8744df7da879fb00baa02ffbb0`. The [R4 contract](G18HBD16_R4_POTENTIAL_GAMMATWO_CONTRACTION_CONTRACT_2026_11_30.md) records the gate scope.

This qualifies the matrix identity for the original `gammaTwo` with both orbital indices in the forward row orientation. The next proofs extract its entries and rotate the fermion-after-two-position terms of the potential.
