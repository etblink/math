# Arithmetic Hopf reconstruction: preservation and zeta-function research contract

**Date:** 2026-12-04 Pacific  
**Status:** ANALYTICAL_CONSTRUCTION + SURVIVED_FINITE_TESTS + PROSPECTIVE_RESEARCH. Not a Lean qualification, an RH proof, or a physical BFSS theorem.

## 1. Scope and provenance

Owner explicitly authorized repository preservation on the existing exploratory Hopf Persistence branch. Preserve the original nine-file replay without alteration; the README's "off-repository" heading records its original provenance rather than its current location. Canonical main remains 3bf7f3a20b178db21f5485cd622d4c540522be5b. The active L0B2A R2 candidate remains the exact tested commit 30b3915d02118e41ebe8d583b299e6aa3c4b14cb (run 47387416318). This is documentation and Python only, no Lean or CI edits; no merger into main, and no incorporation of unrelated off-repository RH proof claims.

The motivating video is https://www.youtube.com/watch?v=toWlpM2DnYA (owner-provided transcript, Gaussian prime splitting, circle lattice counts and the character modulo four). The transcript introduces the arithmetic motivation, not the source-specific Clifford construction. Prior art: Ono's arithmetic quaternionic Hopf fibration (link in README) and Dixon's octonionic lattice construction (hep-th/9501007); do not claim novelty for arithmetic Hopf fibrations or classical sum-of-squares identities.

Original archive SHA-256 (local ZIP, not the Git tree): 369290d027bc50e5f2957ebe3ffbdc97277d35b33998111b377368fbb509712a. All nine extracted files are preserved individually for inspection and reproduction. Original source gamma blob b9b8192055c70f0d001d7982669b9823c55562ed.

## 2. Claim ledger

- AH0: Classical real/complex/quaternionic/octonionic norm-count formulas and Hopf maps. Established mathematics. For d=1,2,4,8, the source sphere has dimension 2d-1 and base sphere dimension d. Lower-dimensional integer Clifford systems in replay are standard models, not claimed restrictions of original BFSS.
- AH1: Exact integer orthogonal frame B=[A(p);kI] in a rational Clifford eigenspace; B^TB=N I and 2BB^T=N I+Gamma(a). Analytical proof by block multiplication in README. All rational base directions are covered (north pole separately), determining the continuous projector field by density. Source matrices are inputs; this does not derive the matrices, gauge-invariant physical dynamics, or topology from unlabelled counts alone.
- AH2: Every occupied shell-fiber's normalized second moment is its full continuous eigenspace projector. CONJECTURAL in general. Exact small-shell integer residuals: 178764 points, 10366 occupied shell/fiber pairs, zero discrepancies; 722 further deterministic random checks (not deduplicated) and 70 distinct extended octonionic checks, no counterexample. 119 Clifford pair checks, 36 integer-frame checks, 2304 source entry comparisons between transcriptions. The matrix equality implies full rank, independently of diagnostic floating ranks. Bounded int64 arithmetic only, not an unbounded exact-arithmetic certificate.
- AH3: Cardinality-preserving pole-label exchange breaks the second-moment projector identity (integer residual 32 at both poles). This demonstrates that counts alone do not identify the marked incidence data; not a proof of philosophical Incidence Before Identity, nor a generic uniqueness result for Hopf fibrations.
- AH4: Fixed-fiber lattice, harmonic theta and Epstein zeta research below. Exact lattice reduction and Mellin identities; modularity/vanishing/zero structure of particular families require further work.
- AH5: Prospective physical bridge. Test whether arithmetic incidence supplies discriminating controls for the source-marked Hopf projector and the bounded original BFSS observable in HPC-ART. No demonstrated coupling to BFSS Hamiltonian spectrum, ground state, physical particle charges or Standard Model. No inference of HoE or RH.

## 3. The precise classical zeta bridge

Use Z_m(s)=sum_{0 != x in Z^m} (x.x)^(-s), absolutely convergent for Re(s)>m/2. This counts a single m-coordinate lattice; the Hopf spinor lattice in dimension d is Z^(2d), hence its unmarked total is Z_(2d), not Z_d.

Jacobi's divisor formulas give, on their absolute-convergence half planes,

    Z_1(s) = 2 zeta(2s)
    Z_2(s) = 4 zeta(s) L(s,chi_4)
    Z_4(s) = 8 (1-4^(1-s)) zeta(s) zeta(s-1)
    Z_8(s) = 16 (1-2^(1-s)+2^(4-2s)) zeta(s) zeta(s-3).

For Z_8, write n=2^a m with m odd. The r8(n)/16 coefficient is sigma_3(m) for a=0 and (sum_{j=1}^a 8^j-1) sigma_3(m) otherwise. With x=2^(-s), its local generating series is (1-2x+16x^2)/((1-x)(1-8x)), producing the stated correction factor. The factors are classical arithmetic, not claims of zero equivalence. In particular zeta(s-1), zeta(s-3) have shifted critical lines, and L(s,chi_4) is a distinct L-function. No claim that all these products have zeros on Re(s)=1/2. The octonionic Hopf spinor aggregate is Z_16, which is not described by these four formulas.

The usual positive-definite lattice theta function Theta_L(t)=sum_{x in L} exp(-pi t |x|^2) and Epstein series satisfy

    pi^(-s) Gamma_Euler(s) Z_L(s)
        = integral_0^infinity (Theta_L(t)-1) t^(s-1) dt.

This follows by termwise integration in the convergence half-plane; analytic continuation and functional equations are classical, not newly proved here. The Riemann hypothesis concerns nontrivial zeros of zeta(s), not arbitrary Epstein zeta zeros or the geometry of the Riemann sphere. CMI's public problem page checked 2026-12-04 continues to identify RH as a Millennium problem; no accepted resolution is assumed.

## 4. Fixed rational fiber = a rank-d integral lattice

For a unit rational direction b on S^d, define P_b=(I+Gamma(b))/2, E_b=im P_b and Lambda_b=E_b intersect Z^(2d). Since E_b is a rational d-plane, Lambda_b has rank d; AH1 gives an explicit independent integer frame in it. For the Clifford quadratic Hopf map h, the identity Gamma(h(x))x=x follows from the norm-composition relation. Conversely if a nonzero x belongs to E_b, then the unit vectors h(x), b satisfy b.h(x)=x^T Gamma(b)x/|x|^2=1, hence h(x)=b. Thus the fixed rational fiber consists exactly of the nonzero vectors in Lambda_b, normalized onto the unit sphere as appropriate. If b=(2kp,|p|^2-k^2)/N with k>0, write x=(u,v) and

    u=A(p)v/k,  v in L_(p,k)={v in Z^d : A(p)v is divisible coordinatewise by k}.
    |x|^2=(N/k^2)|v|^2.

This follows from the block eigen-equations and norm-composition identity. The rational fiber lattice is therefore a scaled isometric image of an explicit congruence sublattice of Z^d. No arbitrary choice of integral octonion order is assumed. This recasts AH2 as a spherical 2-design condition on *every nonempty norm shell* of each of these congruence lattices. It gives a sharper route than enumerating the entire ambient spinor shell.

## 5. Matrix theta / Epstein research target

For a fixed rational b, set

    T_b(t)=sum_{x in Lambda_b} xx^T exp(-pi t |x|^2)
    D_b(t)=T_b(t)-(P_b/d) sum_{x in Lambda_b} |x|^2 exp(-pi t |x|^2)
          = T_b(t)+(P_b/(pi d)) Theta_b'(t).

D_b is a traceless quadratic harmonic theta tensor on E_b. Antipodal symmetry kills first moments. AH2 is equivalent to D_b vanishing for all t>0 for all rational b, since the coefficients of the discrete norm shells must separately vanish. A proof of this vanishing (e.g. from lattice automorphism representations or a modular-form argument) would give the conjecture; a single nonzero coefficient is a counterexample. One should not infer vanishing merely from modularity.

The fixed-fiber matrix Epstein series

    M_b(s)=sum_{0 != x in Lambda_b} xx^T / |x|^(2s+2)

converges absolutely for Re(s)>d/2. AH2 implies M_b(s)=(P_b/d) Z_Lambda_b(s) there. Conversely equality for all sufficiently large real s forces equality of each shell coefficient by uniqueness of Dirichlet series. This is an exact equivalence of the proposed isotropy identity and a matrix-valued zeta factorization on the convergence domain, not an established factorization or an Euler product. The scalar fixed-fiber zeta need not factor like the unmarked classical sums of squares. Its analytic continuation, harmonic theta modular weight/level and zeros must be determined separately. Summing scalar fibers over all rational b recovers Z_(2d)(s) for Re(s)>d by the unique Hopf direction of every nonzero integer vector; summing M_b similarly loses marked data.

This is the concrete research bridge: prime arithmetic -> theta/Epstein series -> rational fiber lattice -> marked Clifford projectors. To connect to RH specifically, a later proof must identify a zeta factor/zero correspondence with justified analytic continuation, control extraneous factors and cancellations, and establish an actual implication concerning nontrivial zeros. To connect to BFSS physics, a separate analytic/source theorem must transfer a nontrivial arithmetic invariant to a gauge-invariant observable or spectral object of the original physical system. Neither link is supplied by the known formulas alone.

## 6. Next steps and stopping rules

1. Reduce fixed-fiber congruence lattices to canonical integer bases (Smith/Hermite normal forms), compute exact rational Gram matrices and classify tested cases up to lattice similarity.
2. Search for exact shell-isotropy mechanisms in all four cases, particularly the nonassociative d=8 case. Associative right-unit symmetry is a possible mechanism for d=2,4 after checking the chosen lattice and multiplication crosswalk. Do not assume right multiplication preserves octonionic fibers. Try deliberately high-denominator directions and shortest-vector shells to falsify AH2; preserve counterexamples.
3. Compare harmonic theta coefficients, lattice automorphism actions and modular levels; compare Z^d with Hurwitz/octavian lattices only with explicit coordinate and norm normalization. Investigate whether the matrix data distinguishes marked exchange-only controls with the same scalar counts.
4. Only after a genuine new theorem, assess whether it supplies a missing HPC-ART ingredient or merely a reproducible algebraic test. Remain Python/analytical first; no new Lean gate solely for this memorandum.
5. Do not label any claim RH-equivalent or a proof of HoE without a separate valid implication. Preserve negative knowledge.

## References

- Epstein zeta-function, Encyclopedia of Mathematics: https://encyclopediaofmath.org/wiki/Epstein_zeta-function
- Epstein Zeta Function, MathWorld: https://mathworld.wolfram.com/EpsteinZetaFunction.html
- Coulangeon, Spherical designs and zeta functions of lattices: https://arxiv.org/abs/math/0611735
- The harmonic strength of shells of lattices and weighted theta series: https://arxiv.org/abs/2308.14309
- Clay Mathematics Institute, Riemann Hypothesis: https://www.claymath.org/millennium/riemann-hypothesis/
- Original arithmetic replay README references and existing HPC-ART consolidated theorem contract. The analysis above derives the indicated formulas; citations supply classical background, not evidence of a new RH result.
