# G18HBD33 R2 paired rotation Haar projection candidate

Candidate status is **STAGED_UNTESTED**. G18HBD32 R3 qualifies the original full \(L^2\) rotation action, its strong continuity and signed-word correspondence, and its probability average on the original physical Hamiltonian graph.

G18HBD33 uses normalized left Haar measure on the compact group of paired rotation triples. The candidate constructs a bounded complex-linear operator by integrating the original orbit map. It checks that the norm is at most one, the operator is idempotent, and its range is exactly the vectors fixed by every paired rotation. The difference between a vector and its average is orthogonal to every fixed vector.

R2 exposes the raw Haar integral in the two norm-bound goals that use the linear and continuous-linear packaging. The [R1 RED diagnosis](G18HBD33_R1_RED_DIAGNOSIS_2026_12_01.md) records both type mismatches and the original evidence.

The candidate specializes the qualified graph average to this normalized Haar measure. For each vector in the original physical Hamiltonian domain, the projected state is again in the domain and its Hamiltonian output is the projected original output. Density of the domain extends preservation to the whole original physical Hilbert space. The independent consumer checks the orthogonal decomposition against the original action and the Hamiltonian identity on both graph coordinates.

Strict qualification requires the pinned toolchain and Mathlib, all frozen blob checks, and successful native and independent builds with axiom reports limited to `propext`, `Classical.choice`, and `Quot.sound`.

The second-charge Hardy estimates remain open.
