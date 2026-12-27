# Triangle Source Atlas — Addendum 01
## Incidence, spectrum, and generative complexity: a four-vertex witness

Date: 2026-12-27 (conversation date). Status: exploratory finite mathematics,
exact local Python replay; neither Lean-qualified nor independently reviewed.
This is a new standalone addendum, not a replacement for the original atlas.

### Provenance and motivations

- [Triangle Source Atlas](Triangle-Source-Atlas.html).
- The owner-supplied Spin(48) Shield diagram (described here, image omitted).
  Its underlying unlabeled graph is K4. Its 3 outer vertices and one interior vertex
  are a visual decomposition; the permutation-invariant 3+1 splitting of the real
  vertex space is instead the sum-zero subspace plus the constant line.
  Neither construction implies physical spacetime. For relative SU(2) BFSS,
  the 48 real fermionic generators form three 16-component spinors.
  See [the matrix-model conventions](https://arxiv.org/abs/1009.3256).
- [WaveX AI: Prime numbers, quantum chaos, spacetime](https://youtube.com/shorts/OyFpFIkMnno).
- [WaveX AI: What is the shortest program that could run the universe?](https://www.youtube.com/shorts/gBZ4mamgNRo).
  Prior conversation inspected published descriptions and sampled frames, not
  independently transcribed audio. No new video inspection is claimed here.
- [Odlyzko, 1987, zeta zero spacings](https://doi.org/10.2307/2007890);
  [Keating, quantum chaos and zeta function](https://seminaire-poincare.pages.math.cnrs.fr/keating.pdf);
  [Arthur, trace formula and Hecke operators](https://www.claymath.org/library/cw/arthur/pdf/31.pdf).
  These motivate spectral inquiry, not a proved common universal operator.
- [Berkeley computability notes, Kolmogorov complexity](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf).
  Unrestricted Kolmogorov complexity is uncomputable. Particular minimality
  results can nonetheless be proved, and bounded finite program classes can be
  enumerated under an explicit halting/evaluation contract.

### Question and witness contract

Within a promised class of two candidate finite simple undirected graphs,
what additional relational observation distinguishes them if adjacency spectra,
including multiplicities, coincide? In particular, what is the smallest
vertex order of an **unlabeled induced-subgraph census** that distinguishes
this pair?

The graphs are the classical rook graph R = K4 □ K4 and Shrikhande graph S.
Their cospectrality is prior knowledge, not a discovery of this project.
Reference: [MathWorld, Shrikhande graph](https://mathworld.wolfram.com/ShrikhandeGraph.html);
[S. S. Shrikhande, The uniqueness of the L2 association scheme, 1959](https://doi.org/10.1214/aoms/1177706207)
(the latter identified bibliographically, not independently read).

Both have vertex set Z4 x Z4. R joins distinct vertices sharing a coordinate.
S joins vertices whose modular difference lies in
{(1,0),(3,0),(0,1),(0,3),(1,1),(3,3)}.

### Exact findings

Each graph is 6-regular; each pair of distinct vertices has two common
neighbors. In particular for its adjacency matrix A and all-ones matrix J,

    A^2 = 4I + 2J,  AJ = JA = 6J.

Both are connected (all distinct vertices have a common neighbor).
On the constant line A has eigenvalue 6; on its orthogonal complement
A^2 = 4I. Since tr(A)=0, the multiplicities of +2 and -2 are 6 and 9.
Hence both adjacency spectra are 6 (once), +2 (six times), -2 (nine times).
Their combinatorial Laplacian spectra are also the same, since L = 6I - A.

The recurrence A^(k+2) = 4 A^k + 2*6^k J proves **all** corresponding
diagonal entries of powers agree, starting at A^0=I and diag(A)=0.
This is stronger than equality of the first 13 moments checked in the script.
It does not identify the full matrix entries of A or its eigenvectors.

| Observation | Rook | Shrikhande |
|---|---:|---:|
| Vertices | 16 | 16 |
| Edges | 48 | 48 |
| Triangles | 32 | 32 |
| K4 cliques | 8 | 0 |
| Neighborhood of every vertex | two disjoint triangles | 6-cycle |
| Edges whose two common neighbors are adjacent | 48 | 0 |
| Edges whose two common neighbors are nonadjacent | 0 | 48 |

Every induced census on at most three vertices agrees, because there is only
one isomorphism type per edge count at those orders. At order 3 the counts
for 0,1,2,3 edges are 96,288,144,32. A 4-clique distinguishes the graphs.
Thus order four is necessary and sufficient **in this census hierarchy for
this pair**, not a global claim about all graph reconstruction.

A particularly economical relational test under the two-graph promise:
choose any edge u-v. Obtain its two common neighbors x,y. Ask whether x-y
is an edge. The reply is yes for R and no for S, on all 48 edges in each graph.
One binary answer is sufficient and zero answers cannot suffice in an ideal oracle interface
given the promise and prior observations; discovering the edge and both common
neighbors may cost more. This is not an unconditional one-bit graph recovery
theorem. R closes the two triangles sharing u-v into a K4; S instead has an
induced diamond (K4 minus the x-y edge).

### Topological refinement

Define the flag (clique) simplicial complex: every complete subgraph on
k vertices is a (k-1)-simplex, including filling each triangle and each
tetrahedron. This is an explicit modeling choice; the underlying graph alone
as a 1-complex has beta1=33 in both cases.

| Flag complex over GF(2) | Rook | Shrikhande |
|---|---:|---:|
| f-vector (vertices, edges, triangles, tetrahedra) | (16,48,32,8) | (16,48,32,0) |
| ranks d1,d2,d3 | 15,24,8 | 15,31,0 |
| Betti numbers (b0,b1,b2,b3) | (1,9,0,0) | (1,2,1,0) |
| Euler characteristic | -8 | 0 |

Thus adjacency spectra, triangle census, and every vertex's closed-walk
counts can agree while the topology of the flag complex differs. The exact
boundary-rank replay uses two GF(2) elimination implementations and checks
d*d=0. These Betti numbers are not statements about the BFSS eigenbundle,
Hopf persistence, or spectral constraints on spacetime.

### Reconnection to the triangular atlas

Each K4 has a three-dimensional cycle space over GF(2); its seven nonzero
cycles form the projective plane PG(2,2), the Fano plane, with lines {a,b,a+b}.
The rook graph contains eight such literal complete-four-vertex configurations,
the Shrikhande graph none. This distinguishes the presence of that specific
incidence configuration, not the presence of every possible embedded Fano-plane
representation. It does not supply an octonionic multiplication, orientation,
or gauge-invariant embedding into BFSS.

The prior signed Shield analogy assigns + to the three spokes and - to the
outer triangle. On K4 the four triangular cycles have negative product, the
three quadrilaterals positive; the latter form one Fano line. No bridge
to odd/even BFSS angular-momentum spectra has been established.

### Proposed downstream use (not authorized implementation)

- Mathematics: ask whether the qualified source theorem permits a well-defined
  spectral counting computation, spectral multiplicity study, or symmetry
  resolved finite approximation. Do not infer chaos or a Hilbert–Polya operator.
- Relational Intelligence: construct a two-model promise problem whose initial
  observations are the shared spectrum and low-order census, and whose witness
  is the common-neighbor adjacency. Separately specify access costs.
- RWE: a possible future laboratory fixture for lossy observation, competing
  maps and model revision. No accepted engine contract is modified.
- Compression: compare description lengths only relative to a declared finite
  encoding/evaluation class and witness contract; shorter models need not be
  better outside that contract. No minimal program length was measured.

The strongest bounded result is a separation between spectral and topological
information and a concrete fourth-order witness. Independent review and a
qualification decision would be needed before treating it as a project theorem.

### Replay

Run with Python 3.12 or compatible Python 3:

    python check_spectral_witness.py > replay.json
    cmp replay.json spectral_witness_receipt.json

The script enumerates all subsets through size six for cliques, all subsets
through size four for edge-count census, all graph edges for the closure witness,
and checks exact matrix identities. It uses no external dependencies, floating
point eigensolvers, or Lean. The calculation checks the specified graphs only;
no unrestricted search for minimal cospectral examples is claimed.

SHA-256:
- check_spectral_witness.py: db2f33f3af7b5ba8e692a3c37ffa734a69c540252250180a544e1c22f8704194
- spectral_witness_receipt.json: c2fa736e1860ec06bd8f9a237e2f7e1b3630e6727fb6afee22270f42954cd22c
