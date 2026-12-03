# G18HBD50 R2 green qualification

G18HBD50 R2 is **GREEN_QUALIFIED** as of December 3, 2026 Pacific. Strict attempt 1 tested `99c785a089f1e7452455f20f732966177774dcd8` on `etblink/math:main`.

| Check | Verified evidence |
| --- | --- |
| GitHub Actions | [Run #47161183002](https://github.com/etblink/math/actions/runs/47161183002) and [job 144448794555](https://github.com/etblink/math/actions/runs/47161183002/job/144448794555) passed |
| Frozen preflight | All 578 Git blob pins passed |
| Toolchain | Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Dependency and native compilation | Lake completed 9,354 dependency jobs. The exact native compile exited 0 |
| Compiled module | SHA-256 `1fd3d2291a08059a7233b9b5eabdb6ab7b2cbdbbb3308709e866ac347c4856ff`. The workflow checked the module before compiling the independent audit |
| Axiom reports | Both native roots and the independent root reported exactly `propext`, `Classical.choice` and `Quot.sound` |
| Qualification marker | `BFSS_G18HBD50_SOURCE_INDEPENDENT_STRICT_GREEN` |
| [Original GREEN archive](run-evidence/G18HBD50_R2_GREEN_47161183002.zip) | GitHub artifact 15756362652, 49,315 bytes, 14 entries. SHA-256 `d36222a98cdc893b5f3d51e3eb639e5ede12bea55ef9288b8b98ea5fd1a8a1fc` |
| [Original dependency checkpoint](run-evidence/G18HBD50_R2_DEPENDENCIES_47161183002.zip) | GitHub artifact 15756725943, 47,742 bytes, 9 entries. SHA-256 `f6a686477126f4d2f7ca9b6e0ca2f36f10e397394580d9265d49ee208dac6897` |
| [Decoded original Actions log](G18HBD50_R2_original_job_144448794555.log) | Git blob `8a5dfed16763e9490c5d409fc763e0b3bccd901e` |

Both ZIPs match GitHub's original sizes and SHA-256 digests, pass ZIP integrity checks, and contain the exact tested-blob manifest.

| Tested file | Git blob |
| --- | --- |
| `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD50PointwiseHaarL2.lean` | `3a5fa5cb33ec79871a2f7ad9c29be0993cd7184b` |
| `lean/diagnostics/P3AuxHardyG18HBD50OriginalPointwiseHaarL2Audit.lean` | `373daca4ba3137981c7bf9c565b9c6435f3c8459` |
| `.github/workflows/bfss-g18hbd50-pointwise-haar-l2-strict.yml` | `a52c82c73f57fbd11ab7950592f137a7abd61840` |
| [R2 contract](G18HBD50_R2_POINTWISE_HAAR_L2_CONTRACT_2026_12_03.md) | `4d5375e6a16725e03881739607c29e7f116fbd00` |

For original smooth columns supported in a common ball, Fubini and the indicator pairing identify the pointwise Haar average almost everywhere with the G18HBD47 Hilbert-space average. The independent consumer constructs its square-integrability witness and checks equality in the original full L² space. This adds the identification to the [continuity result from G18HBD49](G18HBD49_R3_GREEN_QUALIFIED_2026_12_03.md).

The next obligation is smoothness of the pointwise representative, which already has the common compact support bound. Physical gauge equivariance and simultaneous graph-norm convergence remain open. The [R1 diagnosis](G18HBD50_R1_RED_DIAGNOSIS_2026_12_03.md) preserves the independent audit failure that prompted the R2 repair.
