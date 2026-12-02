# G18HBD37 R1 regulated four-plane anticommutator candidate

Candidate status is **STAGED_UNTESTED**. G18HBD36 identifies the original reciprocal-square Hardy weight and gives the integrated coefficient bounds. HARDY-X0 gives the original cutoff product rule and G14 gives the pointwise anticommutator for an individual plane.

The candidate proves that the original reciprocal-square regulator \(f_\varepsilon=(\|x\|^2+\varepsilon^2)^{-1}\) is smooth for positive \(\varepsilon\) and its gradient on the original bosonic carrier is \(-2 f_\varepsilon^2 x\). The original charge product rule then has the correction \(+2i f_\varepsilon^2\Xi_\alpha\). The candidate sums the four literal smooth-core tau maps and identifies their total anticommutator with the orbital and Fock generator from G14. The independent consumer checks the regulated pointwise identity using the literal paired SU(2) tau and Xi coefficients.

The integrated pairing, one-ninth moment identity on the required spinor columns, generator eigenvalue on the chosen spinor line, and graph approximants remain open.

Strict qualification requires the pinned toolchain and Mathlib, the exact frozen blobs, a successful native build and independent audit, and axiom reports limited to `propext`, `Classical.choice`, and `Quot.sound`.
