# FPQ-1D — integrated ART marked readout, polar reconstruction without auxiliary angular data

Date 2026-12-06 Pacific. **INTERNAL_CONDITIONAL_ANALYTICAL_DERIVATION**, no new native qualification. This is distinct from FPQ-1C's pointwise rank-one symbol reconstruction: actual ART expectations integrate over directions. Source [ART v0.2](../hopf-persistence/HPCART_QUALITATIVE_THEOREM_V0_2_TRANSFER_AUDIT_2026_12_04.md), blob 62771e8b85d08a1d83ccd3ce17b6de05ffb52be2, section 5; [ART v0.3](../hopf-persistence/HPCART_V0_3_ALL_TIME_TRANSFER_AND_PERSISTENCE_2026_12_04.md), blob f2363baaeda1b0e292a213b74e4615b420247a14; baseline 209fbeb4930fd06426a9a1d3fec2af142042e7f0. All source channel and transfer premises inherited, not requalified.

## 1. Exact integrated data

For normalized slow state g_tau, define A_ij=integral |g_tau(x)|² n_i n_j dx, where n=x/|x|; M_i=sum_j A_ij gamma_j, as in ART v0.2. A is real symmetric positive definite: a nonzero vector u has u·n zero only on a measure-zero hyperplane, so u^T A u>0. Tr A=1. Existing ART v0.3 asserts m_g=inf_tau lambda_min(A(tau))>0 for each fixed nonzero normalized g, not uniform in g. Use this only under that theorem's stated prepared-state conditions and analytical evidence ceiling.

Let H=Sym16(R) with normalized Hilbert-Schmidt inner product Tr(XY)/16; J:R9→H, J e_j=gamma_j. Clifford anticommutation plus cyclicity of trace gives Tr(gamma_i gamma_j)/16=delta_ij, so J is an isometry. Define M:R9→H by M e_i=M_i. Since A=A^T, M=JA. Therefore
    K=M* M=A²,
    A=K^(1/2),
    J=M K^(-1/2).
This recovers the full original gamma frame using only the nine marked spin-matrix expectations (individual scalar entries supplied by the even gauge-invariant T observables), no separate A^phys readout required for algebraic identifiability. The separate angular observables remain useful as independently measured checks, not redundant experimentally. Unlike FPQ-1C, K here has full rank, not rank one. At a rank-deficient hypothetical angular measure, polar normalization recovers only the range-supported restriction; no recovery on the kernel follows. Raw matrix multiplication of symbols is post-processing of expectations, not a physical operator-product identity.

## 2. Robust reconstruction using a rectangular polar factor

Let N:R9→H be the actual approximate marked data at R,tau, with ||N-M||_(R9→H)≤delta, uniformly in tau. Put a=lambda_min(A)≥m>0 and assume delta<m. Then b=sigma_min(N)≥a-delta>0 by the triangle inequality; B=(N*N)^(1/2) positive definite, Q=N B^-1 an isometry. Write E=N-M and C=J*Q. In the following norms on maps into H use normalized Hilbert-Schmidt; matrix norms on R9 are Euclidean operator norms.

The perpendicular component satisfies
    (I-JJ*) Q=(I-JJ*) E B^-1,
so its norm ≤delta/b. Moreover
    J* E = C B-A,
    E* Q = B-A C.
Subtracting yields
    A(C-I)+(C-I) B=J*E-E*Q.
Since A,B positive definite, the unique solution to AX+XB=D is integral_0^infty exp(-sA) D exp(-sB) ds (differentiate integrand, endpoints; uniqueness by the same argument), with ||X||≤||D||/(a+b). Hence
    ||C-I||≤2delta/(a+b),
    ||Q-J|| ≤ delta/b + 2delta/(a+b)
              ≤ delta/(m-delta)+2delta/(2m-delta).
This provides a linear inverse-gap estimate, not a squared inverse-gap estimate, without assuming commutativity of noisy matrices. For any unit n, ||Q n-J n||_op ≤4||Q n-J n||_h since matrices have size 16. If delta≤m/10,
    4 ||Q-J|| ≤ 4(1/9 + 2/19)=148/171<1.
Thus Q n remains a symmetric invertible matrix with eight positive and eight negative eigenvalues, and the straight-line homotopy to Gamma(n) preserves the gap uniformly in n and tau. Its positive eigenbundle is isomorphic to the original one (FPQ-1C) over S8, and Q(-n)=-Q(n). Continuity of the marked input implies continuity of the polar factor (positive inverse square root on a uniformly gapped positive matrix cone). If data are continuous in tau, the statement is a bundle isomorphism over S8×time as in ART. No exact Clifford relation for Q at finite R.

If each spin-label matrix error obeys ||N e_i-M_i||_op≤epsilon, then delta≤3 epsilon (Cauchy-Schwarz, normalized HS≤op). A sufficient bound is epsilon≤m/30; if only scalar-entry maximum error is known, ||error matrix||_op≤16 max entry error and sufficient entrywise threshold is m/480. These conservative explicit constants are not optimal. ART v0.3's uniform convergence of T expectations and its fixed-state uniform m_g can be used to meet such a threshold asymptotically, conditional on its existing analytical premises. This does not supply a new independent proof of that convergence, a universal bound in g, a finite-R invariant, or arbitrary-state observability. For a single fixed time the same reasoning uses a>0 without v0.3. In particular this route uses only the integrated marked T readout for reconstruction; it should be independently audited alongside, not replace, the current A-based ART method.

## 3. Negative knowledge and research significance

- Pointwise rank-one Gram in FPQ-1C is not the integrated Gram. In general integral(n n^T)² is not integral(n n^T); do not take a square root of a pointwise average of Gram entries as though it were the Gram of averaged M.
- Isotropic A=I/9 is nondegenerate despite no distinguished direction: M_i=gamma_i/9 and polar normalization recovers gamma_i exactly.
- Concentration near a hyperplane can make the smallest eigenvalue arbitrarily small, so no state-independent error tolerance from this argument. A genuinely singular angular measure loses some frame directions.
- An unlabelled spectrum or abstract operator algebra does not encode this marked map. Parity/gauge admissibility of the T family is inherited from ART-L0CD, and original carrier physical access remains subject to that scope. No new claim that products of physical observables have the reconstructed spin matrix products as compressions.
- This is an alternative reconstruction and a useful independent consistency test: compare measured A^phys with sqrt(M* M), and compare A-based Gamma reconstruction with the polar factor where both are conditioned. Discrepancy is informative; agreement is not experimental validation of BFSS or HoE.

Next: adversarial independent audit of ART v0.3 premises and a finite exact test of noncommuting A/B polar perturbations before selecting any native candidate. Source-level PaperLib axiom qualification remains outstanding. No changes to main or CI.
