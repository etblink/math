# G18HBD30 R1 compact averaging on the original Hamiltonian graph

December 1, 2026 Pacific. Baseline `0fa0059600273c01e7ccef905c1e0817e6605064`. **STAGED_UNTESTED.**

The candidate first composes the qualified forward and inverse paired plane actions to obtain exact domain and output witnesses for every finite word. For a fixed original Hamiltonian graph point, it then proves that the average of a continuous compact family of simultaneous state and output limits of these words is a graph point. The probability measure is an explicit input, so the conclusion applies to normalized Haar measure once the source compact action and its orbit hypotheses are constructed. The independent consumer checks the native domain witness and both integral identities separately.

[G18HBD29 R4](G18HBD29_R4_GREEN_QUALIFIED_2026_12_01.md) supplies the one-step witnesses. The original BE closed graph is embedded into the ambient `L² × L²` space using the closed physical subspace in each coordinate. The proof uses the same closed convex integration argument as [UGC3](../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSUGC3GraphHaarProjection.lean), followed by the coordinate integral identities. The full compact rotation action, its projection properties, and the second-charge Hardy bound remain open.

Native source blob `ee5f1f1b4da51af283f7948969c8296f87180baa`. Independent consumer blob `034e468e3e4e785d378864fecb9bc43b62b045e1`. The [strict workflow](../../../../.github/workflows/bfss-g18hbd30-paired-hamiltonian-averaging-strict.yml) checks the exact manual candidate SHA and 335 frozen pins and requires all three axiom reports.
