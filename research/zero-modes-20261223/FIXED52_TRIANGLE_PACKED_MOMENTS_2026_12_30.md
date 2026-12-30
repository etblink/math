# Eight mode triangles: exact diagonal FIXED52 moments

2026-12-30 Pacific. Lead research following the Assistant's [Casimir/Ward report](../zero-modes-claude-ward-20261230/CASIMIR_WARD_AND_LOW_DEGREE_SOURCE_IDENTITIES_2026_12_30.md), commit `1cbccecb58e36b49611ce059ae2cd721e511f9da` from `b34570f6f9bef4e097c863f873432eb93c6330e1`. The assistant's 24 additive files are integrated unchanged. All 16 Lean source hashes match the local receipt; its 58 axiom-root reports contain only standard axioms, all 16 independent checker exits are zero, 24 controls rejected. These are the Assistant's local results (L), not a new Lead Lean replay or a qualification. The 863 compiled donors were reused, including the closure through two source-less archived modules; expiry of artifact 17327040900 remains 2027-03-19. ConsumerBridge binds mass, tau, y and beta to the original O5 consumer. At N=1, the proved ordered-pair counts are 16,16,8,8 respectively; 32 beta pairs (including the eight) follow from their corresponding mass premise.

The new work here is **A+C**: analytical reduction and exact finite computation. No zero mode proved, no Lean run, no gate or workflow requested. Keep the original 52-row trial and the conditional `23·literalA < 10·literalMass` endpoint (L). The old negative result about generic packed contractions remains valid: this is a new structural reduction for a restricted set of fields, not a claim that the full O5 contraction is cheap.

## 1. Literal diagonal field factorizes

From the literal gamma rows, original packed Majoranas and normalization of [the preceding note](FIXED52_CASIMIR_WARD_REDUCTIONS_2026_12_30.md), let K=√2Y. Coordinates are zero indexed. Evaluate at X_8,0=a, X_7,1=b, X_0,2=c, all others zero. The row and column rotations of DiagonalForm.diagonal permit testing invariant scalar moments on diagonals: a proper spatial coordinate permutation sends the conventional rows 0,1,2 to 8,7,0 (there are spare axes to correct determinant); no equality of singular values is required. The seed is invariant under the literal rotations and colour generators. For a normalized Majorana, the packed bit flip of index s is at mode floor(s/2), with the parity and phase from the native theta encoding, interleaved with the three colours. In the cyclic K contraction each of the 16 spin terms for one axis has coefficient i times its literal gamma sign, on two normalized Majoranas. The `term` function derives the two flip bits, parity mask and phase, accounting for right-to-left action. This is the same normalization used by the preceding anchor certificate; direct checks recover its first two norms.

Pair consecutive spin entries (even s, odd s+1) of each 16-term sum. Their two flip bits coincide; their parity masks differ by exactly those bits, and their phases differ by an even power of i. Testing the four endpoint occupations then proves the pairs cancel on equal occupation, and on unequal occupation give a single hopping of magnitude 2, with phase a signed real or imaginary unit. There are eight edges per coordinate, 24 total, and exactly eight connected components, all triangles of packed modes:

    (0,13,14)   (1,2,12)    (3,16,17)   (4,5,15)
    (6,19,20)   (7,8,18)    (9,22,23)   (10,11,21)

Every triangle has one a, one b, one c edge. The local occupation k_j in {0,1,2,3} is conserved by K for all real a,b,c. The literal raw seed has 19,136 nonzero integer coefficients and support in 226 sectors. Their union has 132,002 configurations: 8 sectors dim 1, 32 dim 9, 96 dim 81, 80 dim 729, 10 dim 6561. No full 2^24 array is needed. The result is equivalent to the unpaired 48-term field on all masks by the two-endpoint parity identity, not solely tested at the seed.

This is a concrete new triangle-structure lead in the project's earlier incidence/Fano/Spin(48) visual investigation: it is an exact mode-incidence graph of the literal diagonal Yukawa field, not an illustration. It is basis-dependent, has eight components rather than the Fano plane, and neither gives an invariant physical triangle nor demonstrates a connection to the Hypothesis of Everything. No claim about the full Hamiltonian factorizing.

## 2. Real tensor compression

Group the 24 modes by the ordered triangles above; sort inside each. Reordering a fermionic occupation mask m has phase eta(m)=(-1)^P(m), where P is the number modulo 2 of occupied inverted pairs between the two mode orders. If f is an edge's two-bit mask, P(m xor f)+P(m)=P(f)+linear_f(m) mod 2 by Boolean polarization. For all 24 edges, P(f)=0, the linear term vanishes on the local triangle, and XOR of that linear parity mask with either packed term's parity mask has support entirely within the triangle. This check proves the removal of external parity factors for every mask; omitting the reordering correction would fail on 16 edges. Sign correction is essential.

For k=0 or 3 the local field vanishes. For k=1 label the occupied vertex by its opposite edge axis; for k=2 label the hole. Rephase these three basis vectors by powers of i. The 16 explicit local phase gauges in the JSON certificate yield respectively H and -H, where

    H(a,b,c) = 2 [[0,c,b],[c,0,a],[b,a,0]].

For each local entry, the certificate checks the phase exponent modulo 4. The k=2 case first yields a minus on the a edge and then conjugation by diag(1,-1,-1) gives -H. Consequently K is the sum of local signed H operators on the tensor factors, with identity on the others. This is a unitary signed-permutation description, not an approximation.

At each occupation sector the transformed literal integer seed is entirely real up to one common phase i^j. Strip that phase and common positive gcd; permute like-signed tensor factors. If more minus than plus, reverse all signs and exchange the sign classes; this preserves squared power norms for K (the sign must be restored for odd matrix elements). The resulting 226 sector vectors are exactly scalar multiples of factor permutations of **18 real representatives**. The dimensions sum to **23,266**, and only **3,265** representative entries are nonzero. The receipt stores the complete representative vectors, squared scale weights, and each occupation's factor permutation, signed scale, phase, and overall operator sign. Checking the seed identity requires only its sparse data. The sum of weighted norms at power zero is exactly 8,072,064. There is no assertion that these 18 representatives carry the full original Hamiltonian, Phi or H3. Norm moments only.

In particular, using the raw integer seed w, for each p >= 1,

    ||Y^p s0||² = [sum_r weight_r ||(sum_j sign_j H_j)^p rep_r||²] / (2^p * 8072064).

This is a small, real integer tensor contraction; the factor 2^p comes from Y=K/√2. Both implementations guard signed 64-bit component accumulation before each step; norm accumulation is unbounded Python integer. Local Gaussian phase units and their doubles/halves are represented exactly (no numerical tolerance). Fraction interpolation and all comparisons are exact.

## 3. All six moment polynomials

Write s=a²+b²+c², u=a²b²+a²c²+b²c², v=a²b²c² (globally the elementary Gram invariants). The scalar m_(2p)=||Y^p s0||² is a homogeneous invariant of degree 2p. Independent sign flips of any one diagonal row, accompanied by a spare row flip, are proper rotations. Simultaneous signed row/column permutations give permutations of a²,b²,c². Hence on the diagonal it is a symmetric polynomial in a²,b²,c²; the elementary-symmetric basis s^i u^j v^k, i+2j+3k=p, spans and is independent. The invariant scalar can be compared with this polynomial via DiagonalForm.diagonal. This is a paper global reduction, not a Lean theorem for p>=3 yet.

Seven exact fit triples (001,011,111,012,112,013,122, with digits denoting coordinates) give full column rank for each p=1..6, by exact elimination. Two excluded holdouts (113,123) and the literal anchor (100) agree for all six p. Raw and tensor contractions independently agree on all 60 squared power norms, including zero-moment normalization separately. The raw paired graph action matches the unpaired 48-term direct seed action at 111,123,100. Reversing one edge's sign changes the action. Both methods share the literal decoder, so this is independent evaluation, not independent source binding.

The first new moment, beyond the Assistant's native m2 and m4, is

    m6 = (297640960/3003)s³ + (278873520/1001)su + (24868000/91)v.

The literal sixth-anchor squared integer norm is 6,400,471,203,840. The complete coefficients and all raw/tensor checks for m2,4,6,8,10,12 are in [moments.json](triangle-moments-20261230/moments.json) and [compression.json](triangle-moments-20261230/compression.json).

## 4. Reach and parity

The 10 pure-S sections (both widths, degrees 1,2,3,4,6) have only Y^p s0 times Gram polynomials. Odd scalar moments vanish: at any X choose a proper spatial rotation that acts as -I on the column span (dim<=3), correcting its determinant on the orthogonal complement; scalar rotation covariance and odd homogeneity give zero. Self-adjointness reduces the mass and one-sided Yukawa Gram forms to the moments above. Summing the literal manifest rows with these moment polynomials reproduces **all 110 unordered section-pair records** (55 mass,55 one-sided y), including **191 nonzero rational coefficients** in total. The frozen records are loaded only after deriving the moments. This covers 55 non-parity-zero records plus 55 parity-zero records, partly overlapping earlier L proofs. It does not address tau, beta beyond the existing Ward laws, or the other insertions. It proves no new Lean source identities.

The archive also has the expected 128 ordered parity-zero positions per family, all seven families, verified without assuming that frozen zero implies a native zero. A separate inexpensive native target is parity: establish literal section homogeneity and scalar rotational invariance of the contractions, then send X to -X by a proper rotation as above. For mass and tau (two derivatives) opposite total section degree gives odd homogeneity; for y (linear Y) even total section degree gives odd homogeneity; beta (linear x times a derivative) again opposite parity. Can avoid a proof of orbit transitivity by applying the existing diagonal theorem to each continuous invariant scalar and comparing sign-related diagonal points. For nu,t,v first bind the actual operator/tensor covariance and total-degree parity; do not infer this from frozen zeros. The resulting four-family parity proof is a proposal, not a reported Lean result.

## 5. Reproduce, then formalize incrementally

From the repository root, Python 3.10+ with NumPy >=2.0 and assertions enabled:

    python research/zero-modes-20261223/triangle-moments-20261230/moments.py --root . > /tmp/moments.json
    cmp /tmp/moments.json research/zero-modes-20261223/triangle-moments-20261230/moments.json
    python research/zero-modes-20261223/triangle-moments-20261230/compress.py --root . --raw-receipt /tmp/moments.json > /tmp/compression.json
    cmp /tmp/compression.json research/zero-modes-20261223/triangle-moments-20261230/compression.json

Both executions of each script were byte-identical. The four input Git blob IDs are checked from the repository bytes. No archive is required for these computations, and no adapted contraction module is imported. Python execution is not a Lean timing or memory benchmark. SHA256:
- moments.py: 2b3e409a3f448d253c83473dd2fe233f8121e746289e4fff3c20e07ad53a6597
- compress.py: 6819e885c7676846a69984e69891564167fafd99bb13e53c4e4981830508376e
- moments.json: 9ce07f915cc5b9b897b31e8995b0814095f4ee30eebaa2cb14d83c84424587f8
- compression.json: 6682191f1a5aeff70b14c2b2acca887cf374b1581722b4cea60202c71a66c71d

Next Assistant assignment: reuse packedContraction_intertwines, the existing native seed/square certificate and Casimir/Ward files. Prove generic paired-edge and quadratic parity identities for arbitrary masks; bind the literal 24-edge table and local occupation/phase gauge. Establish the sparse seed reconstruction/18 representatives with Boolean entry checks and exact scale weights (avoid 2^24 enumeration), verify the m6 fit at 100,011,111 and bind its invariant polynomial to all X using DiagonalForm. Benchmark the native cost before extending to m8,10,12; use the seven-points fit or minimal subsets with proven rank, not new massive O5 request-value generation. If proof cost is worse than expected, preserve partial work and measure the direct alternative. Close cheap four-family parity independently if feasible. No need to repeat low-degree L work or Python calculations; retain negative controls for sign, normalization and permutation. Do not start full O5 or a qualification gate. The remaining Phi/H3, derivatives and other families require new work, and archive expiry remains an operational dependency.

## Continuation — December 30

[Assistant proof](../zero-modes-claude-triangle-20261230/TRIANGLE_MOMENTS_AND_PARITY_2026_12_30.md) (L) completes all pure moments, native mass/y and four-family parity. Clarification: the stored gauge_i_powers act on coefficient vectors, inverse phases on basis vectors. [Mixed-core checkpoint](FIXED52_TRIANGLE_MIXED_CORES_2026_12_30.md) (A+C) shows all Phi/H3 cubic coefficients in the same 226 sectors, with exactly the original 18 joint representatives; extension of the edge graph for Phi gives four octahedral graphs. All mass/y records exactly reproduced. Next source binding; no gate or complete O5 result.
