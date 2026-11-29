# Same-H fidelity via range duality — adversarial qualification and native candidate contract

2026-11-28 Pacific. Baseline `2e60dec69884c3cb2fd49dce2c0eaf10e534fa18`. Status: ANALYTICAL_DERIVATION_FROM_SOURCE_CONTRACTS. Existing endpoint remains AUDITED_COMPUTER_ASSISTED_ARGUMENT. No changed witness, coefficients, regulator, qualification, Lean source or CI. This is a shorter proof of the implication, not independent verification of the Hardy or occupation premises. The earlier resolvent and spectral-cutoff routes remain valid alternatives on their stated assumptions.

## 1. Donor retrieval and decision

V7 atlas identifies H-02, PE-SQUARE, PE-CSQF1 and E08-CERTP0. Retrieved current exact source blobs:
- H-02 BE `0afafb8eae4b5efdbd4f95eff2ae1e9352dfe7c5`: originalMinimalPhysicalNormalizedHamiltonian_selfAdjoint, _weakForm_iff, _closed and _domain_dense; generic weakRepresentative_iff_adjoint uses LinearPMap.mem_adjoint_domain_of_exists and adjoint_apply_eq.
- PE-SQUARE CSQF2 `ca2776b68a78a9306d3143743316bc258b7b889c`, strict #46094976004: paired_native_common_square and paired_core_closure_common_square, source_hamiltonian_domain_le; actual domain and action of naturalComp.
- PE-CSQF1 `4ebad73518a7eb148c6d8909c6ed3c94cc65f5fd`, #46092801809: paired_native_output and paired_normalized_form; actual PiLp 2 output, exactly 1/16.
- E08-CERTP0 `f3b4645d85cd611b48cc6f480857659c0b5934c2`, #43621045697: originalWeightedChargeGraph_pairing; originalReciprocalHilbertOutputCLM_inner. Already proves the pairing for a real positive regulator on the original reciprocal graph. Do not reconstruct this multiplication or assume a maximal weighted domain.
- Final audit `143b9df5993c7194edb2f749fa7fcc9ef0bfb78b` and earlier compact-flow column Hardy audit: analytical compact group C, covariance, fixed trial and closed-domain Hardy. Scope remains conditional on those handwritten source-bound premises and finite certificates.

The previous notes retrieved describe a resolvent argument; the atlas does not expose a qualified final range-duality endpoint. Code search returned no matches and is not an exhaustive absence proof. Use the existing adjoint weak-representative machinery, rather than start a spectral calculus implementation. The V7 historical PE-FIDELITY entry mentions an older trial/regulator; do not reuse its numerical bound for the 52-row certificate.

## 2. Abstract range lemma (no spectral calculus)

Let H be densely defined and self-adjoint on a complex Hilbert space P, let F be the fixed subspace of a strongly continuous compact unitary action reducing H, and psi a unit vector in F. Here reducing means W maps D(H) onto itself and commutes with H there. Let A be the normalized Haar average on P. For u in D(H), the map g -> W(g)u is continuous in H graph norm, since H W(g)u = W(g)Hu. Its Bochner integral in that complete norm gives A u in D(H) intersect F and H A u = A H u. A is the orthogonal projection onto F (unitarity, invariance of Haar and inversion).

Suppose, for every u in D(H) intersect F, |<psi,Hu>|² <= c ||Hu||² with c >= 0. For arbitrary u in D(H), <psi,Hu>=<psi,A Hu>=<psi,H A u>; ||A Hu||<=||Hu||. Thus the identical estimate holds on the full natural domain. Let L=closure(range H). Then L^perp=ker H: y orthogonal to range H gives <y,Hu>=<0,u> for every u in D(H), hence y lies in D(H*) with H*y=0 by the adjoint definition and density. Self-adjointness gives y in D(H), Hy=0. Conversely symmetry gives orthogonality. No assertion that range H itself is closed. Since H is closed, ker H is closed (also L^perp).

The estimate extends from range H to L by continuity. Put r=P_L psi. Then <psi,r>=||r||², so ||r||⁴<=c||r||², whence ||r||²<=c (including r=0). Orthogonal decomposition gives ||P_kerH psi||²=1-||r||²>=1-c. If c<1, k=P_kerH psi is nonzero and belongs to the actual natural D(H), Hk=0. The normalized k is a normalizable zero-energy state. Since every W preserves ker H and its orthogonal complement, k is fixed. This uses ordinary Hilbert orthogonal projection, not spectral multiplier calculus, a gap, a coercive inverse or a closed-range hypothesis.

## 3. Literal paired BFSS adapter

P=pairedGaugeData.physicalSpace; Q_a are the actual individual closed self-adjoint charges; H the original normalized Hamiltonian. Let E be their identical common domain, and T:E -> PiLp 2 (SpinIndex -> FullL2 2) the actual originalMinimalPhysicalHilbertChargeColumn. In particular (T u)_a=Q_a u by CSQF1, and h[v]=||Q_a v||² for v in E. For each fixed positive delta, write R for the bounded original reciprocal multiplier 1/sqrt(r²+delta²), including coordinatewise action R_col; for the unit fixed trial psi in E let z be the actual originalWeightedPhysicalChargeColumn graph output, not an arbitrarily chosen section. Define q=||z||²/16, with delta=1/4 and frozen q_delta. CERT-P0 gives <T psi,y>=<z,R_col y> for every ambient Hilbert column y.

For u in D(H) intersect F, CSQF2 domain/action equality implies u in E, Q_a u in E and Q_a(Q_a u)=Hu for every a. Do not assume Q_a maps E into E. The map C^16 -> E, e_a -> Q_a u, is a genuine intertwiner by common closed covariance and fixedness of u. Apply the audited Hardy theorem to each of its columns. This is not an estimate on arbitrary physical vectors. Since h[Q_a u]=||Q_a(Q_a u)||²=||Hu||²,

  ||R_col T u||² = sum_a ||R Q_a u||² <= 16 kappa ||Hu||².

The native common-square and self-adjointness give <Q_a psi,Q_a u>=<psi,Hu>. Equivalently use BE weak-form iff at u and psi and conjugate symmetry; the factor 1/16 is real. Hence <T psi,T u>=16<psi,Hu>. CERT-P0 with y=T u gives

  256 |<psi,Hu>|² = |<z,R_col T u>|²
                  <= ||z||² ||R_col T u||²
                  <= (16 q)(16 kappa)||Hu||².

Thus |<psi,Hu>|² <= kappa q ||Hu||², without any individual weighted-domain membership of u and without applying R as an inverse on an unbounded domain. Section 2 applies, yielding F >= 1-kappa q. This is the same conservative bound, not an additional assumption or improved witness. A rational upper bound K=66/25 for kappa is sufficient: 64*14<30², so F >= 1-K q >0 by the frozen certificate. No dependence on positive resolvent existence or spectral measures in this implication.

## 4. Adversarial checks

Exact rational synthetic controls (executed in a local Python Fraction session; these are endpoint controls, not BFSS computation):
1. Sixteen identical Q=diag(0,1), H=Q², trivial fixed-space averaging, R=I. The restricted estimate on charge columns holds with kappa=1. psi=(3/5,4/5), q=16/25, ||z||²=256/25, ||R_col T e1||²=16 (e1 denotes the second coordinate), squared column pairing=4096/25; Cauchy and F=9/25=1-q saturate. Incorrect q/16 normalization predicts too-large fidelity and is rejected.
2. H=diag(0,1,1/4), all Q=diag(0,1,1/2), fixed subspace first two coordinates, R=I. The restricted range estimate holds for every fixed u with kappa=1. Nonfixed trial equal to third basis vector has q=1/4, actual F=0. Dropping the fixed-trial hypothesis falsely predicts F>=3/4. This tests only the restricted endpoint estimate, not the physical spinor Hardy premise.
3. H=diag(0,1), Q=0, R=I, trial second basis vector: q=0, zero charge-column estimate, F=0. Removing the same-square/normalized-pairing bridge invalidates the conclusion even with exact weighted norm.
4. Analytical nonclosed-range stress case: H e_n=(1/n)e_n on l², H injective, range dense and not closed (sequence y_n=1/n belongs to l² but inverse is constant sequence). Range lemma still applies; a proof that assumes surjectivity onto ker(H)^perp would be false here. No singular inverse required.

These are checks of necessity/normalization, not proof of full source covariance. The two independent Gaussian integration methods share the occupation reconstruction; that assurance boundary remains untouched.

## 5. Bounded candidate contract (prospective only)

Candidate RD0: abstract Hilbert range lemma, using existing LinearPMap plus pinned Mathlib orthogonal projection; input a densely defined self-adjoint H and unit psi, c>=0, quantified squared inner-product bound over D(H). Output a vector k in D(H) with Hk=0 and ||k||²>=1-c, optionally projection characterization. Derive orthogonality via BE weakRepresentative_iff_adjoint or original pinned adjoint API, not assumed closed range. Prove endpoint without compact group or BFSS imports if compatible with pinned donor; no new axiom. Independent consumer with c<1 produces a nonzero kernel member; include synthetic saturating and wrong-hypothesis controls in review. RD0 is generic, not an unconditional BFSS theorem. RD1 source adapter separately accepts explicit fixed-space reducing projection, trial fixedness and Hardy estimate on Q_a u for fixed u in D(H), actual weighted graph, then consumes H-02, PE-CSQF1, PE-SQUARE and E08-CERTP0. Use rational K bound and exact q only after certificate binding. RD2 optional source discharge of compact averaging and Hardy from G14/G15/X0/G16 and core closure. Do not duplicate qualified source graph or pairing proofs.

Before native staging: recover pinned Mathlib API and native checkout; review exact source and independent consumer contract, allowed axioms, all original source pins and retained evidence workflow compatibility. The scoped release forbids activation/dispatch before this review; Lean and lake not available in the current local execution environment. No candidate source or workflow staged. No claim that this is globally the first such range argument. Subsequent effort should focus on RD0 and the G16 source adapter; finite-to-analytical polynomial identity and literal weighted source binding remain the main assurance risks. No further fit, optimization or fixture.

Existing final audit and frozen receipts untouched. Qualification status unchanged.
