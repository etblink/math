# G18HBD32 R3 original paired rotation action candidate

Candidate status is **STAGED_UNTESTED**. G18HBD31 R3 and G18HBD30 R2 provide the compact carrier and the original signed-word Hamiltonian graph transport.

G18HBD32 applies the Fock unitary after the volume-preserving pullback on the original `FullL2 2`. For a spatial matrix \(A\), the orbital argument is right multiplication by \(A\) in the source color-by-space row convention. The transpose reverses the order of orbital maps. Pullback reverses that order again, so the full action multiplies in the same order as the rotation triples. The spinor factor belongs to the paired group and is used in the source charge-column covariance.

R2 addresses the elaboration and lint errors recorded in the [R1 RED diagnosis](G18HBD32_R1_RED_DIAGNOSIS_2026_12_01.md). It fixes the finite Euclidean index and field in the orbital matrix map, makes the identity and continuity proof targets explicit, and transports equality directly in the original plane generator proof.

R3 addresses the failures in the [R2 RED diagnosis](G18HBD32_R2_RED_DIAGNOSIS_2026_12_01.md). It supplies the ambient unitary identities directly, types the two continuity maps before composing them, and fixes the strict lint diagnostics.

The native checks cover the identity, multiplication, norm preservation, strong continuity, and agreement with the original plane action and all signed words. The simultaneous orbit statement approximates a state and its Hamiltonian output with the same words. The independent consumer uses these statements to instantiate the original physical Hamiltonian graph average for any probability measure on the compact group with measurable open sets.

Strict qualification requires the pinned toolchain and Mathlib, exact candidate and prerequisite blobs, a successful native build and independent consumer, and axiom reports limited to `propext`, `Classical.choice`, and `Quot.sound`.

Haar projection identities and the second-charge Hardy estimates remain open.
