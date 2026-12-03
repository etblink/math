# G18HBD51 smooth Haar core candidate contract

December 3, 2026 Pacific. Baseline `a2f2b8f772ee738c707c47ab1962800fea1adc51` on `etblink/math:main`.

The [G18HBD50 R2 qualification](G18HBD50_R2_GREEN_QUALIFIED_2026_12_03.md) identifies the pointwise Haar representative with the original full-L² average. G18HBD51 adds real smoothness in the bosonic variable and constructs an element of the original smooth core. The independent consumer checks evaluation at every bosonic coordinate, support in the supplied closed ball, and exact equality after applying `coreToL2`.

The native proof expresses the orbit as evaluation of real continuous linear operators on the original smooth columns. The compact rotation enters through a continuous parameter map. The existing `OAI.RVM.SmoothCompactFamily.ofJoint` and `OAI.RVM.contDiff_integral_smoothFamily` lemmas transfer smoothness to the Haar integral. The independent proof uses the original orbit support bound and G18HBD50's almost-everywhere identity. Physical gauge equivariance and simultaneous graph-norm convergence are future obligations.

| Item | Git blob |
| --- | --- |
| Native source | `48734ea9539cd63f8d15b48572715a07788a1c6e` |
| Independent consumer | `1928045a2a2339d6e6435042de5054ebca91e0ae` |
| Existing compact-family donor | `ce728ce2d792379588654f746e8e78651b2aa41a` |
| G18HBD50 R2 qualification | `b6263723654f6fcfa589eb98a89bdba0c3bd235c` |
| Manual strict workflow | `5ec66ead9a90f4831b24697a43cb52620bc416ea` |

The manual workflow checks the exact approved full candidate SHA on `main`, verifies the baseline parent and unchanged dependency tree, checks both candidate source blobs, and builds against Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Qualification requires both named roots to compile independently under strict options and report axioms drawn only from `propext`, `Classical.choice`, and `Quot.sound`. The workflow uploads the dependency checkpoint and original logs for every outcome.
