# AH4-A — Complete scalar fiber zeta classification, height refinement, and continuous-readout obstruction

Date: 2026-12-04 Pacific. Baseline 9ec93a8da71c1b39fc94bf51ff7f7eb2d3db27f7. Original Gamma9 blob b9b8192055c70f0d001d7982669b9823c55562ed. Depends on AH2-O/E1/E2. Internal analytical derivation, exact independent bounded replays; no Lean qualification, external referee report, novelty claim, or RH inference. Standard integer coordinates are fixed; lower-dimensional systems are the existing standard comparators, not source BFSS restrictions.

## 1. Explicit type and absolute scale, all four dimensions

Use d=1,2,4,8, q=p.p>0, k>0, gcd(k,p_1,...,p_d)=1, N=q+k^2, b=(2kp,q-k^2)/N. Let L=ker(A(p) mod k) in Z^d, Lambda_b its graph v -> (Av/k,v), and e=v_2(k), t=v_2(q), r=rank(A mod 2) when e>0. Put g=gcd(k,q). Let c be the squared scaling factor in L ~ sqrt(c) T for canonical lattice T. Then Lambda_b ~ sqrt(lambda) T with lambda=N*c/k^2. The complete classification is:
- e=0 or t<=e: c=k^2/g, T=Z^d.
- e>0,t>e,d=8,r=4: c=k^2/g, T=E8.
- e>0,t>e,d=8,r=1 or 2: c=k^2/(2g), T=D8 or D4+D4 respectively.
- e>0,t>e,d=4: necessarily e=1,t=2, all p_i odd and r=1; c=k^2/(2g), T=D4.
- e>0,t>e impossible for d=1,2 by primitivity and the square residues mod 4. For d=4, number of odd coordinates is 1,2,3,4; all four odd gives q=4 mod 8, two odd gives q=2 mod 4. No higher valuation is possible.
North and south poles have Lambda_b ~ Z^d with lambda=1, separately.

Proof refinement of AH2: its local index and integrality results give c=k^2/g and unimodularity for e=0 or t<=e. Odd k gives oddness from k times any coordinate basis vector. For e>0,t<=e work over Z_2: L_2=2^e A^T W/q where W=Z_2^d, since q divides 2^e in Z_2. The norm form normalized by c is a unit times the ordinary dot product on W, hence odd. Global parity is determined at 2. Use small-rank odd unimodular uniqueness to get Z^d. For t>e and r=d/2, the prior image/kernel equality gives L_2=A^T W+2^e W. For v=A^T u+2^e w, q||u||^2+2^(e+1)u.Aw+2^(2e)||w||^2 is divisible by 2^(e+1). With c's dyadic valuation e this is an even integral unimodular lattice. In d=8 it is E8. For rank 1,2 use AH2-E1/E2, including c's dyadic exponent e-1; the odd part is m^2/gcd(m,q), m=k/2^e. For d=4 all-odd p, mod 2 A is the all-ones matrix by the standard XOR-permutation blocks. Pull back the odd-part similarity as in AH2-E1: its binary orthogonal reduction fixes the all-ones vector. The remaining parity condition gives D4 and squared scale c. This also completes the scalar type classification for the lower-dimensional comparators.

Every canonical T above has gcd of Gram entries equal to 1 (cubic has a unit norm, D/E types have vectors of mutual inner product 1 or -1). Thus c is intrinsic Gram content of L, not an arbitrary scaling. Use determinant convention det(Gram), not covolume. Lower-dimension isotropy also follows from these canonical types, in agreement with the direct symmetry proof.

## 2. Rational height and scale

Define H(b) as the least positive integer with H(b)b integral (primitive rational base height). For nonpole b let delta=gcd(N,2kp_1,...,2kp_d,q-k^2), so H=N/delta. For odd primes l, valuation(delta)=valuation(g): if l divides delta, l divides both q and k, and some p_i is a unit; then valuation is min(v_l(q),v_l(k)). For 2 and k odd, delta is even exactly when q is odd, then v2(delta)=1 (an odd p_i gives a 2kp_i of valuation 1). For k even, at least one p_i odd; hence v2(delta)=min(t,e+1), since q +/- k^2 have that lower bound and when t<e+1 each has valuation t. Consequently
 lambda = 2 H if T=E8 or (k odd and q odd);
 lambda = H otherwise.
At poles lambda=H=1. This refinement fixes the absolute squared norm scale of every scalar fiber zeta. In particular the factors 2^{-s} due to the norm convention for E8 and due to lambda are distinct and must both be retained.

## 3. Scalar formulas

Define Z_T(s)=sum_{v in T, v!=0} (v.v)^(-s) in Re(s)>d/2, x=2^(-s), sigma_j(n)=sum_{a|n} a^j (zero if n is not a positive integer), and chi4 the real character modulo 4. Then:
- Z_Z1=2 zeta(2s).
- Z_Z2=4 zeta(s)L(s,chi4).
- Z_Z4=8(1-4x^2) zeta(s) zeta(s-1).
- Z_D4=24x(1-2x) zeta(s) zeta(s-1).
- Z_Z8=16(1-2x+16x^2) zeta(s) zeta(s-3).
- Z_D8=16x(7+8x) zeta(s) zeta(s-3).
- Z_(D4+D4)=48x(1+4x) zeta(s) zeta(s-3).
- Z_E8=240x zeta(s) zeta(s-3).
The fiber formula is Z_Lambda_b=lambda^(-s)Z_T(s). These identities extend meromorphically by uniqueness of continuation. The prior matrix factorization M_b=(P_b/d) Z_Lambda_b continues similarly.

Derivation: the classical Jacobi four- and eight-square identities give r4(n)=8(sigma_1(n)-4sigma_1(n/4)) and r8(n)=16(sigma_3(n)-2sigma_3(n/2)+16sigma_3(n/4)). The latter follows equivalently from the signed divisor formula; the local factor at 2 is (1-2x+16x^2)/((1-x)(1-8x)). D_n is the even coordinate-sum sublattice of Z^n, equivalent to even squared norm for integer vectors. Its Epstein series is the even-norm portion of the cubic series. Subtract the odd part, 8(1-x)(1-2x) times zeta(s)zeta(s-1) in rank four and 16(1-x)(1-8x) times zeta(s)zeta(s-3) in rank eight. This yields the D4 and D8 formulas. With nome u in (0,1), theta3=sum u^(n^2), theta4=sum (-1)^n u^(n^2), theta2=sum u^((n+1/2)^2), one has Theta_D4=(theta3^4+theta4^4)/2 and Theta_D8=(theta3^8+theta4^8)/2. Standard E8=D8 union (D8+(1/2)^8) gives Theta_E8=(theta3^8+theta4^8+theta2^8)/2. Jacobi theta3^4=theta2^4+theta4^4 implies 2 Theta_(D4+D4)=3 Theta_D8-Theta_E8, including constant terms. Classical even unimodular E8 theta equals normalized E4, so its coefficient at squared norm 2n is 240 sigma_3(n). Therefore Z_(D4+D4)=(3 Z_D8-Z_E8)/2, yielding the displayed polynomial. Do not replace orthogonal-sum theta multiplication with multiplication of Epstein series.

Classical references: NIST DLMF 27.13 https://dlmf.nist.gov/27.13 ; Jacobi sums-of-squares formulas https://pmc.ncbi.nlm.nih.gov/articles/PMC26345/ ; E8 theta https://en.wikipedia.org/wiki/E8_lattice (classical E4 identification); Griess small-rank uniqueness https://www.sciencedirect.com/science/article/pii/S0022314X03001070 . Prior AH2 discriminant proof dependencies crosschecked at reference level: Weyl reduction O8+(2) https://math.ucr.edu/home/baez/octonions/integers/integers_12.html ; Milgram finite quadratic modules https://www.degruyterbrill.com/document/doi/10.1515/forum-2022-0353/html . These reference checks and internal proof review are not external referee certification.

## 4. Explicit zero obstruction and RH interpretation

In rank eight, every scalar fiber zeta has common factors zeta(s)zeta(s-3); the remaining factors are lambda^(-s) and a finite polynomial in 2^(-s). Ratios between two fiber series cancel the common zeta factors meromorphically. The scalar classification alone supplies no new independent condition on the zeros of zeta(s).

The nonzero polynomial roots are: Z8 x=(1 +/- i sqrt(15))/16, modulus 1/4; D8 x=-7/8; D4+D4 x=-1/4; E8 none. Thus Z8 and D4+D4 have explicit local-factor zero progressions at Re(s)=2, and D8 at Re(s)=log_2(8/7), approximately 0.192645. The D8 progression has Im(s)=(2j+1)pi/log 2, so no pole cancellation. This is an unconditional example of nonreal Epstein zeros inside the strip 0<Re(s)<1 away from 1/2, *not* counterexamples to RH. The shifted factor zeta(s-3) has its own critical strip 3<Re(s)<4. At s=1 the pole of zeta(s) cancels the trivial zero of zeta(s-3), consistently with Epstein theory; at s=4 there is the usual pole. E8 isolates ordinary zeta zeros in 0<Re(s)<1 because the shifted zeta has no zeros there and x never vanishes. An RH equivalence obtained this way merely restates RH and is not a proof mechanism.

## 5. First arithmetic discriminator beyond second moments

Let S be the unit-normalized shortest shell of T, and J4(T)=|S|^(-2) sum_{u,v in S} (u.v)^4. This is intrinsic under scaling and orthogonal coordinate changes. It is the squared Frobenius norm of the normalized fourth-moment tensor. For a uniform sphere in dimension 8 it is 3/(8*10)=3/80. Exact shell data:
- Z8: 16 vectors, J4=1/8.
- D8: 112 vectors, J4=5/112.
- D4+D4: 48 vectors, J4=1/16.
- E8: 240 vectors, J4=3/80.
The values are all distinct. For cubic, for each root only the two antipodal vectors contribute; for D8 the fixed-root distribution has 2 unit absolute inner products and 48 of absolute 1/2; for D4+D4 it has 2 unit and 16 of absolute 1/2. For E8 direct integer pairwise enumeration with doubled coordinates gives the stated value. It equals the sphere value, as expected from E8's higher design symmetry. The fourth tensor's orthogonal projection onto the invariant symmetric tensor is the sphere tensor (same double trace), so this equality also implies isotropic fourth moment. No stronger E8 design strength is needed here. These discriminators require access to arithmetic shell data. The universal second moment P_b/d cannot distinguish their intrinsic lattice types as abstract metric planes.

Same height example: k=2, p=(1,1,1,0,1,0,0,0) (r=2) and p=(0,0,0,0,1,1,1,1) (r=4) both give q=4,H=2. The respective lattices are sqrt(2)(D4+D4) and 2E8. Their shortest squared norms are 4 and 8 and shortest-shell sizes are 48 and 240. Thus height alone does not determine type. These exact binary ranks were replayed.

## 6. Dense-type theorem and operational obstruction (AH5 boundary)

For the d=8 source system, each of the four similarity types occurs densely on S8. On the stereographic chart parameter u=p/k in R8, choose k tending to infinity through odd primes for cubic, and choose p within a bounded coordinate error of ku. If every coordinate is divisible by the prime, adjust one by 1. Primitivity follows, and u is approximated. For each exceptional type choose k=2l with l tending to infinity through odd primes, and enforce the binary parity mask of the preceding same-height examples (for D8 all eight entries odd). Choose each p_i within 1 of ku_i with specified parity (tie arbitrary). If all coordinates divisible by l adjust one by 2, which preserves parity and destroys divisibility by l. Some coordinate odd, hence gcd(k,p)=1. Then e=1, q divisible by 4 (all-odd gives q divisible by 8), so t>e; binary rank equals 4,2,1 respectively. By section 1, type is E8,D4+D4,D8 respectively. The stereographic map is continuous and its image is S8 minus north pole; closure includes north pole. Thus every open base neighborhood meets all four types.

Exact marked P_b does determine b by b_i=tr(gamma_i P_b)/8 and, with the fixed Z16 coordinate lattice, determines type by intersection. So arithmetic is not a new independent variable beyond an exact marked projector *plus* the lattice. But the type function on rational b has no continuity point, and has no continuous extension to S8. Indeed every arbitrarily small neighborhood contains each class; ||P_b-P_c||_op=||b-c||/2 by the Clifford relation. J4 and shortest-shell cardinality inherit this discontinuity.

This is a precise no-go for a globally continuous, noise-stable classification solely from the norm-convergent projector in ART-TRANSFER. It is not a no-go for all possible additional quantum observables, arithmetic structure, or discontinuous exact computation. Nor does it refute Hopf persistence. A continuous Spin(9)-invariant scalar of the direction is also constant by transitivity; a selected integral coordinate lattice generally breaks that continuous symmetry. We have not demonstrated that BFSS dynamics select such a lattice.

Conditional bounded-height recovery: if an additional premise supplies H(b)<=B (integer B>=1), the rational candidate set is finite. Distinct b,c differ in at least one rational coordinate by >=1/B^2, hence ||P_b-P_c||_op>=1/(2B^2). An approximate projector within strict 1/(4B^2) of the true P_b identifies the unique nearest candidate in operator norm. This makes arithmetic classification robust on any given finite height-bounded codebook, provided the source mark and integral lattice are known. ART-TRANSFER gives no physical height bound and no uniform global rate, so this is a conditional interface, not a physical identification.

## 7. Next research target: global marked incidence rather than individual scalar fibers

Every nonzero integral spinor in Z16 has a unique rational Hopf direction by the quadratic map. Thus for Re(s)>8, absolute convergence gives
 Z_Z16(s)=sum_{b in S8(Q)} Z_Lambda_b(s)
          =zeta(s)zeta(s-3) sum_T C_T(2^(-s)) sum_{b:type T} lambda_b^(-s).
This equality is a global incidence/height series relation, not an Euler product for the individual type series. The type-resolved rational height functions may hold more arithmetic information than the fixed-fiber series; they must be studied separately. Initial next step AH4-B: derive type-height counts or local density formulas with independent checks, determine whether the resolved series contain new arithmetic factors, and test the marked exchange controls. Do not infer a physical RH or HoE implication. AH5 remains open with the continuous-readout obstruction now explicit. Prior-art search found Ono's integral Hopf fibration and known discrete Hopf/lattice constructions; novelty of this source-specific full classification and density statement remains unverified. No new Lean gate or main merge.

## 8. Reproducibility and disposition

Executed exact Node.js BigInt replay (commit 2f5ee0798c47817d3f64ef86ccde568cb6e0de8b): eight coefficient checks for each norm 1..512 (4096), four J4 checks, three binary rank checks =4103/4103. Independent generation via convolution of coordinate count polynomials, parity selection and half-integer coset; no fitted theta coefficients. Half-integer coset parity is paired by flipping one coordinate. E8 roots used doubled integer coordinates. Initial exact Python SymPy HNF replay: 384 seeded primitive samples across d=1,2,4,8 and k=1,2,3,4,6,8,12,16,24,32,64,128; random sample omitted D8 so added 18 fixed mask cases with mixed denominators. Final 402 cases, all assertions passed; counts Z1=96,Z2=96,Z4=94,D4=2,Z8=89,E8=12,D4+D4=7,D8=6. Python script commit f5fef3199b45950181be6bcca53413328624b914. HNF confirms scale, normalized Gram content, parity, determinant, integrality, congruence and height, not lattice isometry from Gram determinant alone. Analytical classification supplies that step.

AH4-A complete internally, subject to independent audit of the inherited AH2 proof. AH4-B proposed. AH-RH and AH5 not closed. Preserve all prior records and historical RED evidence. Main untouched, no new Lean/CI launches.
