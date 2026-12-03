# G18HBD45 R1 RED diagnosis

[Run #47023438103, attempt 1](https://github.com/etblink/math/actions/runs/47023438103) tested `3121002d26292d6eb88eebbdecdfad902129e3be` on `etblink/math:main`. All 506 frozen pins passed and Lake completed all 9,041 dependency jobs.

The native compile exited 1. At line 37 the multiplication proof for the product-algebra map left unevaluated nested scalar products and opposite coefficient orders. At line 85 the spatial matrix proof left `-E₈ᵢ + Eᵢ₈ = Eᵢ₈ - E₈ᵢ`. The strict linter also reported unused simplifier arguments at lines 43 and 121. Both provisional native reports contained `sorryAx`, and the independent consumer was skipped.

R2 multiplies each pair of scaled terms in the specified coefficient order before additive normalization, closes the matrix equality by additive normalization, and removes the unused simplifier arguments. The half- and quarter-turn statements and strict axiom checks are identical to R1.

| Evidence | Exact locator |
| --- | --- |
| Native source | Git blob `d9543d54946b82942c818722683b079046525891` |
| Independent consumer | Git blob `4469d13391e073abd6176b8992c2fc0d5fa112b3` |
| Workflow | Git blob `c1dbc7592ea754ba38f06d633819af2012522b23` |
| [G18HBD45_R1_DEPENDENCIES_47023438103.zip](run-evidence/G18HBD45_R1_DEPENDENCIES_47023438103.zip) | GitHub artifact 15681650709, 15,985 bytes, 9 entries. SHA-256 `4ff91dfab7a2b6fca6910dbb9245dc8acf7533eec621cc30b7afc6711c5f2e6f` |
| [G18HBD45_R1_RED_47023438103.zip](run-evidence/G18HBD45_R1_RED_47023438103.zip) | GitHub artifact 15681165635, 17,577 bytes, 11 entries. SHA-256 `4e949bda6fe6196f2e12a6d2a5a194d9c6291c58d8fe49de2cb8453a3e21bf79` |
| [Decoded original Actions log](G18HBD45_R1_original_job_143970517728.log) | Git blob `bddd5bb517da71f3c9920371b97ec763e901cd9b` |

Both original ZIPs match GitHub's recorded sizes and SHA-256 digests and passed entry integrity checks. Their tested-blob manifests match the exact run.
