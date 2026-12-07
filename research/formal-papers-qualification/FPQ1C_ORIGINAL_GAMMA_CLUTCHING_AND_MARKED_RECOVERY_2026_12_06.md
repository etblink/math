# FPQ-1C — original Gamma9 eigenbundle, marked Weyl-even readout and stable recovery

Date 2026-12-06 Pacific. **SOURCE_BOUND_INTERNAL_ANALYTICAL_DERIVATION / EXACT_FINITE_CONTROL**, not native Lean qualification, novelty claim, or physical existence theorem. No external dependency required. Baseline main 209fbeb4930fd06426a9a1d3fec2af142042e7f0. Original source [SU2RealGammaProbe.lean](https://github.com/etblink/math/blob/209fbeb4930fd06426a9a1d3fec2af142042e7f0/lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2RealGammaProbe.lean), blob b9b8192055c70f0d001d7982669b9823c55562ed, explicitly contains symmetric real Clifford matrices and signed permutation arrays. The exact replay parses those arrays; previous native qualification evidence inherited, not re-executed.

## 1. Direct original carrier construction

Write the original spin space as R8⊕R8 in the literal source coordinate order, and n=(w,t)∈S8⊂R8⊕R. The ninth matrix is diag(I8,-I8). For i=0,...,7 let B_i be the upper right block of gamma_i. The first eight source gamma matrices are off-diagonal, symmetric; B_7=I8. Put B(w)=sum_i w_i B_i. By the two block Clifford relations,
    B(w) B(w)^T = B(w)^T B(w) = |w|² I8.
Hence the literal original source matrix
    Gamma(n) = [[t I8, B(w)], [B(w)^T, -t I8]]
is a symmetric involution on S8, with trace zero and positive/negative rank eight projections P±=(I±Gamma)/2.

For z=(x,y)∈S15 define h(z)_i=z^T gamma_i z. The first eight coordinates are 2 x^T B_i y, and the ninth is |x|²-|y|². For fixed x the eight vectors B_i^T x are orthogonal of squared length |x|² (by the upper block anticommutation), hence form an orthogonal basis if x≠0. Parseval gives sum_i (x^T B_i y)²=|x|²|y|²; x=0 is trivial. Thus |h(z)|=1 exactly. For any unit n,
    n·h(z)=z^T Gamma(n) z=||P+ z||²-||P- z||².
Since |z|=1, n·h(z)=1 iff P- z=0. Since h(z) and n are unit, n·h(z)=1 iff h(z)=n. Therefore
    h^{-1}(n) = unit sphere in im P+(n).
This identifies every fiber, not merely one distinguished fiber or a coordinate-equivalent map. E+ is the actual rank-eight source eigenbundle.

## 2. Smooth frames and absolute Euler number

On U_N={t>-1}, a=sqrt((1+t)/2), the orthonormal frame map of E+ is
    V_N(n) q = (a q, B(w)^T q/(2a)).
On U_S={t<1}, b=sqrt((1-t)/2),
    V_S(n) q = (B(w) q/(2b), b q).
Direct block multiplication yields Gamma V_N=V_N, Gamma V_S=V_S; norm identities yield V_N^T V_N=V_S^T V_S=I8. They are onto E+ by rank. Both formulas are smooth even at their respective poles. On overlap
    q_S = V_S^T V_N q_N = B(w)^T q_N/|w|.
For t=0 the clutching map is w↦B(w)^T∈O(8), in SO(8) by connectedness of S7 and B(e7)=I8. Evaluate at the first north-frame basis vector e0: D w=B(w)^T e0. Exact original arrays give
    D(w0,w1,w2,w3,w4,w5,w6,w7)=(w7,w0,w3,w1,w4,w6,w2,w5),
a permutation with determinant +1. The classical Euler-obstruction clutching characterization gives |<e(E+),[S8]>|=1; evaluation has degree +1 in the stated standard equator and target coordinates. A signed Euler convention must specify the orientation of the base and the north/south gluing convention; we do not infer signed equivalence with external PaperLib, nor claim an independently qualified characteristic-class computation. E- is antipodal pullback of E+. This recovers FPQ-1B's geometry directly in the original carrier and bypasses the old TauCeti API gap. No new general principal S7 action.

## 3. Gauge-invariant, parity-even marked data: exact reconstruction on the double cover

Use the source-bound [ART-L0C/D readout audit](../hopf-persistence/HPCART_L0CD_ANALYTICAL_READOUT_AUDIT_2026_12_04.md), blob 7b0cebef0cfd51d786affc4903a6034130a98a1c, and [HPC0ABC](../hopf-persistence/HPC0ABC_EXCHANGE_CONTROL_AND_MARKED_WITNESS_2026_12_03.md), blob 01cb17df9dc4dd48e9472e63dba950760edb627e. The actual bounded physical observables T_{i,alpha,beta} are even signed Majorana bilinears with bosonic coefficients; they are equivariant multipliers for the exact paired color action and preserve the physical equalizer. On the specified undressed channel their compression has scalar factor m_R(s) times the spin-label matrix
    M_i([n])=n_i Gamma(n).
Here the matrix has sixteen real spin labels, not the 2^24-dimensional Fock carrier. At the level of the normalized pointwise channel symbol (factor removed where m_R>0), the M_i are well-defined over RP8 because n→-n changes both signs. This is not a new proof of source covariance, an assertion that arbitrary-state raw expectation matrices equal pointwise channel symbols, or a claim of direct experimental access. Existing ART localization/normalization and transfer premises remain necessary.

Equip Sym16 with normalized Hilbert-Schmidt pairing <A,B>_h=Tr(AB)/16. Directly,
    K_ij = <M_i,M_j>_h = n_i n_j.
Thus the whole marked family determines the base projector K without an externally supplied independent geometric projector (at this ideal symbol level only). K determines the tautological line L_[n]⊂R9. Form its unit double cover
    D(K) = {([n],v): K v=v, |v|=1}.
It is canonically S8 with v=±n. On this cover define
    G(v)=sum_i v_i M_i.
Then G(v)=Gamma(v) exactly, and P+(v)=(I+G(v))/2 recovers the original eigenbundle, including the clutching construction above. On the other sheet it exchanges E+ and E-. No continuous global choice of sheet exists; no individual E+ descent to RP8 is claimed. The marked map [n]↦(M_0,...,M_8) is an embedding (continuous injective on compact RP8 into a finite-dimensional Hausdorff space); its Gram inverse supplies the line. This uses all nine labelled matrices in the fixed original spin frame and the Euclidean structure of their index space. It is not a conclusion from the abstract unmarked response bundle alone (HPC0ABC exchange control still applies). Nor is Tr(M_i M_j) necessarily the expectation of a product of physical operators: this is a nonlinear post-processing of *reconstructed symbols*, not a product-compression identity. Discarding the mark or using only an individual M_i is not licensed: at n_i=0 that component is zero for every such n. An abstract gauge invariant observable algebra need not provide these symbols at every direction.

## 4. Stability against uniform errors in the marked symbols

A conditional quantitative robustness result independent of the external megatheorems. Let \hat M_i([n]) be a continuous family of real symmetric approximate symbols on RP8, with
    sup_[n] (sum_i ||\hat M_i - M_i||_op²)^(1/2) ≤ delta.
Write A:R9→Sym16, A u=sum_i u_i M_i, and \hat A analogously with the normalized HS norm. The ideal A has operator norm one and A*A=K. The error bound implies ||\hat A-A||≤delta by Cauchy-Schwarz and normalized HS≤operator norm. Thus
    ||\hat K-K|| ≤ eta=2delta+delta²,    \hat K=\hat A*\hat A.
If eta<1/2, the top eigenline of \hat K is simple and separates from the other eight by at least 1-2eta (Weyl perturbation). Denote its projector \hat P. Over the ideal cover choose v=\hat P n/||\hat P n||. This is well-defined and continuous because an eigenvector v of the top eigenvalue lambda≥1-eta satisfies
    ||(I-K)v||≤eta/(1-eta)=s<1,
by applying I-K to \hat K v=lambda v. The choice obeys n·v>0, v(-n)=-v(n), and identifies the approximate line's unit cover with the ideal one. This argument also shows the canonical orientation transfer is not a global sheet choice over RP8.

Put \hat G(v)=sum_i v_i \hat M_i. The ideal contribution is (v·n)Gamma(n). Consequently
    ||\hat G(v)-Gamma(n)||_op ≤ delta+1-sqrt(1-s²).
If this bound is <1, the symmetric straight-line interpolation remains gapped at zero, gives rank eight, and identifies the reconstructed positive bundle with E+. For example delta≤1/5 gives eta≤11/25, s≤11/14, and the bound is at most 6/5-sqrt(75)/14<1. A convenient per-component sufficient condition is sup ||\hat M_i-M_i||_op≤1/15. These are sufficient not optimal thresholds; no claim that the present physical readouts meet them. This is a *marked-symbol* perturbation theorem, requiring uniform continuous approximate data on RP8; compare ART v0.3 for its different prepared-state dynamical transfer result. No inference of a finite-R Clifford algebra, exact conservation, arbitrary-state persistence, or BFSS ground-state existence.

## 5. Exact replay and controls

[fpq1c_gamma_clutching_replay.mjs](fpq1c_gamma_clutching_replay.mjs) checks the original source blob then parses its signed permutation arrays. The same replay function was executed directly on the fetched arrays (not a native build): 81 Clifford matrix identities, 128 block identities, 891 marked-Gram entries on eleven integer direction controls, 80 north-frame and norm controls on ten rational sphere base points (72 south-chart transitions when t≠1), determinant D=+1, one single-readout negative control. Matrix checks are exact integer arithmetic, all values within JS safe integer range for fixtures. The algebraic arguments extend the statements beyond finite fixtures; no claim of independent Lean validation. The Gram identity also checked antipodal evenness on each direction. Do not conflate source pin checks in the stored runner with local checkout execution; source was fetched by exact commit and its blob verified by provider metadata.

## 6. Research disposition and connections

FPQ-H1 -> original Gamma9 direct all-fiber theorem route; FPQ-1B -> exact original transition; FPQ-Q1 -> parity restriction; ART-L0C/D -> marked physical symbol route; HPC0ABC -> negative unmarked exchange control and positive marked recovery. This is a concrete reconciliation of topological persistence with incidence-level observability. It does not reopen L0C1 native RED, certify a new theorem, prove the HoE, nor replace the primary BFSS existence route. Next: independent adversarial review of the actual ART directional reconstruction map (including denominators, localization and continuity), a source-bound noisy-marked-symbol contract, and narrow native theorem consumers only after separate authorization. Native external axiom replay remains blocked.
