# G18HBD53 second-charge joint approximation candidate contract

December 3, 2026 Pacific. Baseline `16af9e171be80bcc36d8f32ae91758b9cf28e80b` on `etblink/math:main`.

For `u` in the domain of the original physical Hamiltonian, RD1B supplies a second-domain witness for each input `Q_a u` and identifies `Q_a (Q_a u)` with `H u`. The qualified common-domain equality used by CSQ-F1 places these inputs in the original joint charge domain. The original closed graph then supplies one family of invariant-core seeds that approximates all sixteen inputs and every joint charge output within the same prescribed positive tolerance.

The independent consumer checks the common closed-ball support bound, the literal input estimates, every output-coordinate estimate, and the diagonal estimates against the original Hamiltonian output. The common radius may depend on the family and tolerance. This candidate supplies the seeds for the subsequent compact rotation graph transport and Haar averaging.

| Item | Git blob |
| --- | --- |
| Native source | `6891e16af57d21632e47f787640165e90df86d98` |
| Independent consumer | `14829fa1eb5cde5d20a7b6dc96219bc8df2c198f` |
| Manual strict workflow | `2c47d6c2186b842acf5362cd2063b2bf31fb0630` |

The manual gate checks the exact approved candidate SHA on `main`, verifies the baseline parent and unchanged Lean dependency tree, pins both candidate files, and builds against Lean 4.34.1 with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. Qualification requires the two native roots and the independent root to compile under strict options and report only `propext`, `Classical.choice`, and `Quot.sound`. The run preserves the original dependency checkpoint and qualification evidence.
