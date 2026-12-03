# G18HBD52 R2 invariant Haar core candidate contract

December 3, 2026 Pacific. Baseline `30fd450d20b73e1250789c39a7e3ed927aed24fb` on `etblink/math:main`.

The [R1 diagnosis](G18HBD52_R1_RED_DIAGNOSIS_2026_12_03.md) traces the native failure to rewrite matching under an applied lambda. R2 adds one explicit `change` before the rewrite. The theorem still transports the original gauge-invariant seed columns through plane words, the compact rotation closure, and the Haar integral. The independent consumer checks the exact pointwise average, common support bound, full-L² image, and pointwise gauge equation.

| Item | Git blob |
| --- | --- |
| R2 native source | `9ceaf7656c18b007c8390e4fd2166b16cca03a96` |
| G18HBD52 independent consumer | `bd7ad4e6f52fd84fff909c2f3974ed8b59fe0e06` |
| Previously qualified G18HBD51 independent audit | `1928045a2a2339d6e6435042de5054ebca91e0ae` |
| Manual strict workflow | `715c28d64eaea0799bb5041adf7d1d7d0d758bd5` |

The workflow requires the full approved candidate SHA on `main`. It checks the baseline parent and frozen Lean source tree, pins the two candidate proof files, and builds their dependencies on Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Qualification requires both G18HBD52 declarations to compile with strict flags and report only the allowed axioms `propext`, `Classical.choice`, and `Quot.sound`.
