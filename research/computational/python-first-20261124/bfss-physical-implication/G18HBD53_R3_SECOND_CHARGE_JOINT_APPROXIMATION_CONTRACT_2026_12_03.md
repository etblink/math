# G18HBD53 R3 second-charge joint approximation candidate contract

December 3, 2026 Pacific. Baseline `2fd3b581551408f71cafeb6ba2e9ece723095b5b` on `etblink/math:main`.

The [R2 diagnosis](G18HBD53_R2_RED_DIAGNOSIS_2026_12_03.md) records the remaining concrete graph-range equality timeout. R3 proves simultaneous approximation for arbitrary algebra and gauge data using the qualified source graph equality and the original core graph set. The paired BFSS theorem specializes that helper to the actual second-charge inputs. The public theorem statements, diagonal proof and independent audit are retained. Transport through Haar averaging remains open.

Focused Lean checks compiled the generalized proof and the independent audit proof against simplified source types and the pinned Mathlib API. Native qualification against the original BFSS imports is pending.

| Item | Git blob |
| --- | --- |
| R3 native source | `9a731d1e2b33f031bf238b390e52bfbc01788236` |
| Independent consumer | `14829fa1eb5cde5d20a7b6dc96219bc8df2c198f` |
| Manual strict workflow | `f0684cba3c85ca6f697a16602fe8249d23a1e1cd` |

The gate checks the approved full candidate SHA on `main`, the baseline parent, the frozen Lean tree and the candidate source blobs. It uses Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Qualification requires both native roots and the independent root to compile under strict flags and report only `propext`, `Classical.choice`, and `Quot.sound`.
