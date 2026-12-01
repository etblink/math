# G18HBD34 R2 fixed second-charge spinor column candidate

Candidate status is **STAGED_UNTESTED**. G18HBD28 qualifies the original native charge-column formulas for each plane and its inverse. G18HBD31 and G18HBD32 qualify the compact closure of signed plane words and their action on the original \(L^2\) space. G18HBD33 qualifies the Haar projection and identifies its range with the vectors fixed by the compact action.

R2 removes the two redundant simplifier arguments recorded in the [R1 RED diagnosis](G18HBD34_R1_RED_DIAGNOSIS_2026_12_01.md). The original theorem statements and independent audit carry forward.

For a Haar-fixed state in the native charge domain, the candidate checks that the joint charge column intertwines the original compact rotation action and the real spinor factor, complexified on the sixteen column indices. It uses the inverse charge formula to obtain forward covariance on each column, and the forward formula to obtain inverse covariance. Finite matrix multiplication propagates the identity to signed words, and continuity propagates it to the compact group.

For a Haar-fixed input in the original Hamiltonian domain, the candidate identifies the columns with the actual closed individual outputs \(Q_a u\). The independent consumer checks that the same vector is in \(D(Q_a)\), its second charge output is \(H u\), and it satisfies the compact spinor covariance identity.

This supplies the covariance input to the [analytical second-charge Hardy argument](local-exact/FIXED52_COMPACT_REDUCTION_AND_SECOND_CHARGE_HARDY_2026_11_29.md). The regulated estimate and its transfer through core approximation remain open.

Strict qualification requires the pinned toolchain, Mathlib, exact source and evidence blobs, a successful native build and independent audit, and axiom reports limited to `propext`, `Classical.choice`, and `Quot.sound`.
