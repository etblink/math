# FIXED52 literal source binding and exact weighted margin

December 18, 2026 Pacific. The frozen reconstruction is identified with the literal trial in all seven contraction families, using the analytical polynomial support and covariance argument and exact finite source replay. Its coefficients and the 13 original fitting points are unchanged. The archived weighted computation now has a source-bound numerical input. The existence implication uses the reviewed analytical premises. Integrated native Lean qualification remains open.

## From checked values to global equality

The [derivative audit](FIXED52_DERIVATIVE_MULTIPLICITY_AND_TANGENT_AUDIT_2026_12_18.md) verifies how 27 coordinate derivatives reduce to weighted representative sums at each fixture, including the zero-column cases. The [independent replay](local-exact/fixed52_literal_sparse_replay.py) regenerates occupation vectors from the pinned 52-row manifest and seed. It builds the Pauli-word gamma matrices, all three ordered core families and all 16 homogeneous sections. The archived contraction values are used as comparison targets. Full direct differentiation controls passed at 001, 011, 012 and 111.

The checked rows differ by contraction family.

| Contraction | Rows used | Largest number of columns |
| --- | --- | ---: |
| Mass and y | 15 static fixtures | 10 each |
| v | 15 static fixtures | 12 |
| τ | 10 complete derivative fixtures | 8 |
| β | 10 complete derivative fixtures | 10 |
| ν | 38 diagonal matrix components | 25 |
| t | 38 diagonal matrix components | 30 |

The 10 complete derivative fixtures are 001, 012, 011, 111, 013, 112, 023, 113, 114 and 223. Fixture 223 is an excluded holdout used for independent validation of the frozen polynomials. Each positive diagonal in the matrix witness was checked at its own coordinate or a transported representative. On a zero diagonal the singular-value factor makes both matrix entries zero.

The [rank verifier](local-exact/fixed52_source_rank_binding.py) restricts each degree design to its own source-checked rows. It independently checks the pivot minors in both the invariant basis and the alternate basis, modulo the prime 1,000,003. All 54 family-and-degree cases have full rank in both bases. The largest scalar derivative designs have 8 columns for τ and 10 for β. The largest matrix design has 30 columns for t. See the [source inventory](fixed52_literal_source_inventory_2026_12_18.json) and [rank receipt](fixed52_literal_source_rank_receipt_2026_12_18.json).

The [polynomial support and covariance argument](FIXED52_GLOBAL_POLYNOMIAL_UNIQUENESS_AND_SOURCE_BOUNDARY_2026_12_18.md) places the literal contractions in precisely these domains. The unchanged coefficient records agree with the source-checked values, so their difference from the corresponding literal polynomials is in the kernel of a full-column-rank matrix. Odd-degree records vanish by the sign symmetry. This establishes all 1,312 global polynomial identities and identifies all 35,040 archived values, including evaluation points and directions whose occupation arithmetic was not independently rerun to completion.

## Weighted form and Gaussian moment readback

Write `M` for the mass and `H` and `A` for the unweighted and squared-radius weighted charge energies. The [normalized Clifford check](FIXED52_HIGHER_CORE_AND_WEIGHTED_OPERATOR_SOURCE_CONTROL_2026_12_18.md) and the [analytical source audit](local-exact/FINAL_ANALYTICAL_AUDIT.md) identify the seven contractions in the weighted integration-by-parts identity. The derivative of the weight gives the B2 insertion in the skew kinetic term and CV in the mixed term. The ordered Gaussian pair corrections have coefficients −1/8 for β and v and +1/8 for the trace of the right profile matrix times t. The Gaussian decay justifies the integrations by parts. The common positive Gaussian amplitude cancels from the quotient.

The pinned [determinant-MGF computation](local-exact/FINAL_ANALYTICAL_AUDIT.md) was rerun from its exact source (blob `33ad0c17c119cc5ff61d15b29ff503a47da35541`). Its output matched the archived receipt byte for byte (blob `46998a342121a658140b3131621ed99dabcf6c33`). The computation checks all 256 ordered section pairs, 12 width-block values and three totals. The [exact margin receipt](fixed52_literal_weighted_margin_receipt_2026_12_18.json) contains the resulting rational values.

For the literal trial with regulator 1/4, the exact arithmetic gives `25M − 66(A + H/16) > 0` and `(A + H/16)/M ≈ 0.377102447074019572`. The reviewed Hardy endpoint then gives a rational lower bound of approximately `0.00444953972458833` for the squared kernel projection of the normalized trial, since the Hardy constant is strictly less than 66/25. Lean qualification of the full source-to-weighted-form composition and final existence theorem remains open.

## Reproduction and execution record

The Python driver constructs the source expressions and a separate C++ kernel applies signed occupation-mask permutations. Guarded primitive arithmetic uses signed integer components below 2^62 and records the exact common factor separately. Sections use signed 128-bit accumulation below 2^126. Their signed base-2^30 digit products accumulate in lanes with absolute bounds below 2^88, then recombine as Python integers. Tangent derivatives use the previously audited infinitesimal generators and check exact division. The `--direct` option applies the literal ordered Leibniz rule in every requested direction and computes the parity and stabilizer zeros arithmetically.

The original longer jobs reached execution limits and the workspace restarted after the first rank run. The inventory conservatively records the successful checks observed in the tool output. The pivotal 134 direction 00 was rerun after restart and reproduced 408 static and 904 directional values. Removing this direction from the inventory causes the degree-18 t rank test to fail. The determinant witnesses and MGF result were regenerated after restart. The [134 machine receipt](fixed52_134_direction_00_receipt_2026_12_18.json) records the rerun. To independently replay the source evaluation inventory, use the unchanged archive with SHA-256 `049469a0b3fe72849708a001906412efdc8ed965958e4f2302804408eecf2608`.

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror -shared -fPIC \
  fixed52_sparse_exact.cpp -o fixed52_sparse_exact.so
python fixed52_literal_sparse_replay.py ARCHIVE.zip results 001 012 011 111 013 112 023 113 114 223
python fixed52_literal_sparse_replay.py ARCHIVE.zip results 123 --direction 00 --direction 11
python fixed52_literal_sparse_replay.py ARCHIVE.zip results 122 --direction 00
python fixed52_literal_sparse_replay.py ARCHIVE.zip results 134 --direction 00
python fixed52_literal_sparse_replay.py ARCHIVE.zip results 125 --direction 00 --direction 11
python fixed52_literal_sparse_replay.py ARCHIVE.zip results 124 --direction 00 --direction 11
python fixed52_source_rank_binding.py ARCHIVE.zip ../fixed52_literal_source_inventory_2026_12_18.json
```

The rank verifier checks the archived identity pins and determinant witnesses against the supplied execution inventory. The occupation replay above generates the source comparison evidence for that inventory.
