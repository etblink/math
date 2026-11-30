# G18HBD15 R5 strict qualification

November 30, 2026 Pacific. **GREEN_QUALIFIED.** [Run #46469655605](https://github.com/etblink/math/actions/runs/46469655605) and [job 142028072887](https://github.com/etblink/math/actions/runs/46469655605/job/142028072887) tested main commit `2c2afa6a59f632c892025de30e42315109b268f7`.

| Check | Result |
| --- | --- |
| Frozen environment | 115 blob pins, Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Native build | All 9,050 jobs passed, including `paired_charge_eq_kinetic_add` and `pairedKinetic_covariance` |
| Independent consumer | `original_paired_kinetic_covariance` compiled against its own literal finite sum after the two formulas were compared at variable rank |
| Axiom reports | All three roots list exactly `propext`, `Classical.choice` and `Quot.sound` |
| Final sentinel | `BFSS_G18HBD15_SOURCE_INDEPENDENT_STRICT_GREEN` |
| Original archive | [Artifact 15404256244](https://github.com/etblink/math/actions/runs/46469655605/artifacts/15404256244), 20,747 bytes, ten CRC-checked entries. [Preserved ZIP](https://chatgpt.com/library?file_id=libfile_3d7b3a717d288191a2050aa80cc75a62&account_id=personal). |
| SHA-256 | `c771f0c230cdf6e01786cd9aa5ed21111b4629642aabd3435a7f7012763db38f` |
| Original job transcript | [Decoded job log](G18HBD15_R5_original_job_142028072887.log), Git blob `b32004031de94f5d61767f032fb962e38c62ab5d` |

The tested source, consumer and workflow blobs are `72aca86717eee78c01b1708fd8f8fba452f03e01`, `e3a854a185d71c12281836dbcd1e2ee09f9d5edb` and `d68078f7e92d12323d7dde3f072a5d564b2ce14e`. The [R5 contract](G18HBD15_R5_PAIRED_KINETIC_COVARIANCE_CONTRACT_2026_11_30.md) records the exact scope.

This qualifies the literal kinetic summand under the paired smooth-core plane action. The charge decomposition fixes the potential summand needed for the next covariance proof. Its gammaTwo coefficients carry two orbital indices, each in the same forward row convention used for the kinetic contraction.
