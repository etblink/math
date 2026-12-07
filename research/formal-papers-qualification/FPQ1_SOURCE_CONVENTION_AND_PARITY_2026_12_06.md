# FPQ-1 — Source convention bridge and two forward deductions

Date 2026-12-06 Pacific. **INTERNAL_ANALYTICAL_DERIVATION + FINITE_EXACT_CONTROL; not native qualified.** See [donor register](README.md) for immutable pins. Executable control: [fpq1_basis_convention_replay.js](fpq1_basis_convention_replay.js). The replay logic was executed in a JS analysis environment; not a Lean build. No formal gate opened.

## 1. Exact source convention, not a visual analogy

The existing [ART crosswalk](../hopf-persistence/hpcart_transfer_octonion_crosswalk.js) at base commit 209fbeb4930fd06426a9a1d3fec2af042e7f0, blob 98106098aeb9d993aa9e1bf8206d8c78d868b093, provides orthogonal input maps A,B and output map C (called inputLeft, inputRight, toStd in the replay), with C B_source(x,y) = (Ax)(By). The original ninth Gamma coordinate is the difference of squared block norms; the first eight are twice the source bilinear map. In this note write a=Ax, b=By, d=||a||²-||b||², and let J denote octonion conjugation.

PaperLib [DivisionHopf.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/AlgebraicTopology/Sphere/DivisionHopf.lean) uses the ordered output
    P(u,v) = (||u||²-||v||², 2 v star(u)).
It is NOT the literal product (d,2ab). Source inspection of [TauCeti coordinate isometry](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/CayleyDickson/Quaternion.lean), blob 7705a5288d41ee16637adf61bfb42dad94984e02, confirms tuple order (first quaternion re,i,j,k; second quaternion re,i,j,k). PaperLib FanoBasis, blob e5ba276b78b96d255c8ebdd85d94a157cc778564, uses exactly this order, the identity and seven signed imaginary units, with oriented cycles 123,145,176,246,257,347,365.

Using anti-multiplicativity of conjugation, an explicit correction is
    P(a,Jb) = (d, 2 (Jb)(Ja)) = (d, 2 J(ab)).
Thus (id_R ⊕ J) P(a,Jb) = (d,2ab).
No reassociation of a triple product occurs. Compose input with diag(A,J B), and output with C on the first eight original coordinates and move the original ninth coordinate to index zero. Equivalently, let R(w,t)=(t,Cw) and L(x,y)=(Ax,JBy). Then
    P L = (id_R ⊕ J) R G_source
on the unit sphere, with the equality also for the homogeneous quadratic extensions to R16. This is an analytical crosswalk proposal with an exact finite control; the prior internal source crosswalk is inherited rather than requalified. The native equivalence on the two pinned carriers, with the exact original source and external axiom closure, is still open.

Conjugation on O has determinant -1. Both the input conjugation block and the output conjugation block reverse orientation before accounting for A,B,C; the coordinate move of one real coordinate across eight is even. Do not silently claim an oriented equivalence, a Spin(9)-equivariant equivalence, or preservation of signed characteristic classes without tracking those determinants and equivariance. Set-level map equality implies fibers correspond under the input isometry; it does not independently prove smooth local triviality or a free S7 group action.

## 2. Exact control executed

The local independent Fano table was reconstructed from unit/square rules and all seven oriented cycles, then compared with the previously used quaternion-pair formula. Corrected PaperLib mixed term checked on every pair of basis elements, with a naive direct-identification negative control.

| Control | Result |
|---|---:|
| Quaternion-pair multiplication vs Fano table | 64/64 |
| Corrected conjugation convention | 64/64 |
| Naive same-coordinate mixed-term mismatches | 14/64 |
| Residues satisfying d(d-1)=0 mod 2 | 0,1 |
| Residues satisfying d(d-1)=0 mod 8 | 0,1 |
| Residues satisfying d(d-1)=0 mod 16 | 0,1 |

Bilinearity makes exhaustive basis-pair equality an algebraic proof of the corresponding real bilinear equality for these explicitly specified tables, not a proof that two independently compiled Lean representations are definitionally identical. The negative control is important: uncorrected conventions fail. The current replay does not re-execute the original Gamma9 arrays or independently compile TauCeti.

## 3. Arithmetic consequence with a strict conditional boundary

The inspected [HopfDegreeObstruction](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/AlgebraicTopology/Sphere/HopfDegreeObstruction.lean) assumes a tracked megatheorem for the higher degree obstruction. If H f1 ≃ f2 H, the external statement gives deg(f1)=d² and 2r | d(d-1) for r=4,8. Since consecutive integers are coprime, the full 2-power divides exactly the even factor (unless zero); hence d ≡ 0 or 1 mod 8 for H and mod 16 for O. The elementary congruence deduction is unconditional as an implication from divisibility; the topological premise remains unqualified in this project. These are necessary, not sufficient, degree conditions. For example d=8 satisfies the quaternionic arithmetic condition but not the octonionic condition. This does NOT establish a prime-selection rule, RH, a physical constraint or lattice selection. For r=1, real Hopf double cover admits degree d commuting lifts of degree d, not d² in general (power maps on the unit circle). For r=2 complex Hopf map, the higher obstruction is not licensed; complex-conjugation/reflection supplies a degree -1 base control. Preserve the real case and the previous AH5B stop.

## 4. Parity-resolved witness consequence

PaperLib MajoranaMonomials represents 2m normalized Majoranas and phase-adjusted products M_A, with trace-orthogonal basis and parity operator Pi. Its statement isEvenFockOp_iff_trace_odd_zero equates commuting with parity to vanishing of all odd monomial trace coefficients. For m=24, Fock dimension 2^24=16,777,216, each parity block 2^23=8,388,608, and the even complex operator algebra dimension 2^47=140,737,488,355,328. The even monomials form a basis of the parity-preserving operator algebra under the CAR basis hypotheses.

For any density operators rho,sigma, equality of every even monomial expectation is equivalent to equality of their parity-twirled states E(rho)=E(sigma), where E(X)=(X+Pi X Pi)/2. Proof: E kills odd coefficients, fixes even coefficients and is self-adjoint under the Hilbert-Schmidt pairing. The basis expansion reconstructs E(X) uniquely. Counterexample to full state tomography: choose orthonormal parity eigenvectors u+,u- and normalized psi±=(u+ ± u-)/sqrt(2). Their rank-one density operators differ but have the same E-image. This is an abstract analytical proposition; not a qualified BFSS theorem or claim that parity-twirled states are the entire physical gauge quotient. Original carrier equivalence, original normalized CAR, gauge-invariant observable algebra, trace and parity convention, and independent axiom audit remain required. Gauge invariance can restrict observables further. Do not enumerate 2^48 operators.

## 5. Next gate recommendation

First independently audit FPQ-H1/H2 and Q1 theorem closures on a separate external checkout. Prepare small carrier adapters using source equations, not new broad imports. Exact native theorem comparison, explicit orientation/equivariance, and original Fock/gauge restriction precede any application to HPC or SCC. The active physical existence route remains first priority; no Lean or CI actions from this research branch yet. No merge requested or performed.
