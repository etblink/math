# G18HBD52 invariant Haar core candidate contract

December 3, 2026 Pacific. Baseline `ae1b921dbabf5fe93cb03aadddb3fcf139c2ba07` on `etblink/math:main`.

The [G18HBD51 R1 qualification](G18HBD51_R1_GREEN_QUALIFIED_2026_12_03.md) constructs a smooth-core representative of the original spin-column Haar average. G18HBD52 takes the seed columns from the original gauge-invariant smooth core and proves that their Haar average has an original gauge-invariant smooth-core representative. The independent witness retains the pointwise values, the common support ball and the exact original full-L² image. It also checks the pointwise boson–fermion equivariance equation for every original `SU(2)` gauge transformation.

The proof uses G18HBD26 and G18HBD20 for positive and inverse plane steps on invariant-core inputs. G18HBD31 and G18HBD32 pass from plane words to the compact group by strong continuity and closedness of the original physical subspace. Finite complex linear combinations and the Haar integral stay in that subspace. The independent audit imports the existing G18HBD51 audit and transfers its full-L² identification to invariant-core membership. Simultaneous graph-norm convergence remains open.

| Item | Git blob |
| --- | --- |
| Native source | `49ecf375befda3bafd6eeeaef25121a12c7ef686` |
| Independent consumer | `bd7ad4e6f52fd84fff909c2f3974ed8b59fe0e06` |
| Previously qualified G18HBD51 independent audit | `1928045a2a2339d6e6435042de5054ebca91e0ae` |
| Manual strict workflow | `3be899833cf73591151071f9ad438c455aa3a5e4` |

The gate checks the full approved candidate SHA on `main`, the baseline parent, the unchanged Lean dependency tree, and the exact candidate source and consumer blobs. It builds against Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. It compiles the G18HBD51 audit for use as an import, compiles the native source, and checks the independent consumer against that compiled module. Qualification requires the two new named roots to report axioms drawn only from `propext`, `Classical.choice`, and `Quot.sound`. The workflow preserves the dependency checkpoint and run evidence.
