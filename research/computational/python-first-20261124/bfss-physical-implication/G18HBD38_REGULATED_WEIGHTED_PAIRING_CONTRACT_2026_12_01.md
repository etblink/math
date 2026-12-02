# G18HBD38 R1 regulated weighted pairing candidate

G18HBD38 R1 is **STAGED_UNTESTED**. [G18HBD37 R5](G18HBD37_R5_GREEN_QUALIFIED_2026_12_01.md) supplies the pointwise regulated anticommutator. Core supplies charge symmetry, the original smooth-core inner product in the Hilbert space, and integrability. G15 supplies self-adjointness of the summed tau coefficient via its real Clifford coefficients.

The candidate checks the original regulated tau multiplier's symmetry on the full smooth core and integrates the pointwise anticommutator against a smooth test vector. On the diagonal, the mixed charge and tau terms give twice the real part of their Hilbert pairing. The independent audit expands the cutoff term with the literal paired SU(2) tau and Xi coefficients.

The separate estimates of the generator and correction integrals, one-ninth moment on the required spinor columns, generator eigenvalue on the chosen spinor line, and graph approximants remain open.

Strict qualification requires the pinned Lean and Mathlib, exact frozen blobs, the native build and independent audit, and axiom reports limited to `propext`, `Classical.choice`, and `Quot.sound`.
