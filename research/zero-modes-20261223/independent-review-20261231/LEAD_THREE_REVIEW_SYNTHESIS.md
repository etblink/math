# Three-review synthesis: SU(2) BFSS uniqueness

31 December 2026 (Pacific). Lead disposition (A+C, **not Lean, not qualified**).
Mathematics baseline: `5c6f5ad67d9e0346f061e0a141af0d0637dbe02a`.
Rank-transfer supplement: `bed5241a907eb1404a3307a7962ff08e59389b33`.
Existence remains the independent FIXED52 local theorem and source-only replay; none of these reviews certifies it.

## Evidence preserved and scope

- [Claude report](REPORT.md), original review commit `ed8e5c31e2d9621f51257a43becb2ac2e3c9f360`, reads frozen Lean sources and analytical R1–R4; no Lean run. Uniform overlap tails and smooth extension of the corrected section were not independently rederived. It did not read the subsequent rank-transfer supplement.
- [ChatGPT report](CHATGPT_REPORT_ORIGINAL.txt), independent derivation of R1, not the rest of the uniqueness proof; literal gamma match and integer replay recorded in [preliminary reconciliation](LEAD_PRELIMINARY_R1_RECONCILIATION.md).
- [Gemini report](GEMINI_REPORT_ORIGINAL.pdf), 34 pages, 2409828 bytes, SHA-256 `469de086b45e6e8c13b7a4acbb7714ace6428cab52b5065c5bc1e76781e3df69`, Git blob `080ce2be6c1516b789224758307b811220c2a943`. Read its text and rendered mathematical pages, particularly pp. 4–6, 9–24. Explicitly no program-source access; primary OpenAI preprint access truncated. G1–G5 are conceptual/literature-based and proposed arguments, not source validation. The bibliography and external priority/rigor claims were not independently audited here.

## Decisions

| Obligation | Disposition |
|---|---|
| R1 | Two independent reconstructions agree with the original, with opposite J conventions reconciled. Formalize literal square/coefficients, then actual torus action, full-turn grading, self-adjoint realization and Fourier/graph closure. Use stronger form inequality if cheap. |
| G1/R4 | Moment-free dilation and cutoffs, strictly sub-gap finite-vector comparison valid; see existing rank-transfer supplement and improvement below. |
| G2/R3 local | Free effective SO(3) action on nonzero vacuum simplifies slice, IMS lower bound with two scalar ground-line functionals. Both reviews support approach, not native coefficient/metric or domain proofs. |
| G3/R3 transport | Keep supplement's closed-range inequality and kernel-only finite-mesh injections. Gemini's norm-resolvent/Riesz route is sufficient, but stronger and unnecessary. |
| G4/R2 | Retain corrected one-chart separated lift with positive Weyl phase and selected charge quotient bounded above by pi²/8 after successive cutoff limits. Fix a good cutoff, then h large. Crucial unclosed analytic input: transition overlaps, tails, smooth corrected section/domain and literal binding. |
| G5 | Keep full-Hamiltonian su(4|2) positivity proposal as secondary exploration, not a replacement for the shorter reviewed route. No exact algebra, parity selection, ladder/common domains or eigenfunction binding to our literal operator has been supplied. |

## Corrections/qualifications to Gemini

1. Page 16 Prop. 4.1: strict limsup overlap inequality is SUFFICIENT, not an iff for eventually strict sub-gap Rayleigh quotient. With normalized u_i, asymptotically orthonormal u_1,u_2, energies tending to (0,0,L), and overlap norm tending to alpha<1, the maximal generalized eigenvalue tends to L/(1-alpha²). If the ratio is exactly 2, the limit alone cannot decide whether each finite quotient is <2. Ingredients 3 and 4 only assume a limsup for the third energy, so limits or joint/subsequence information must be specified; separate limsups give a conservative bound. Proof/counterexamples below and in `check_overlap_review.py`. Source 5 is listed as unknown_url. Do not treat its numerical chart as a certificate.
2. Page 10 Prop. 2.1: orthogonality to chi_i² times a local ground line does not imply <chi_i psi, ground>=0. Use functionals <chi_i psi, ground> (with the actual slice measure/Jacobian), exactly as our existing rank-two comparison does. The proof only needs rank at most two, not parity or recovery of both ground lines. The inverse metric perturbation is a form comparison before discarding tangential terms, not an additive bounded operator claim.
3. Coordinates p. 6/17: if x is the massless-unit coordinate, the unit-mass coordinate is y=m^(1/2)x=h^(-1/3)x for m=h^(-2/3). The displayed y=h^(1/3)x elsewhere refers to the opposite direction and must not be used with that naming. Existing S_h phi(x)=h^(27/6) phi(h^(1/3)x) is unambiguous.
4. Page 18 full singlet separated trial: multiplying an abelian Gaussian by a radial cutoff has an O(delta^7) bare nine-dimensional cutoff energy; it does NOT on its own show that tensoring the fast vacuum yields that limiting physical energy. Our local derivation shows an order-one uncorrected residual; the actual lift needs the gauge-density cancellation, fast correction, equivariance and derivative/tail estimates. Gemini recognizes this remaining obligation on p. 31. No zero-energy separated vector or O(delta^7) bound on the original full operator has been certified.
5. G5 (pp. 19–24): promising conditional positivity argument, including a two-raising-operator singlet estimate. The singlet gap 2 in our mass-one convention is the SAME numerical threshold as the selected-charge gap already derived. Gemini's comparison through its weaker 2/3 coercivity estimate gives a smaller odd bound, but is not the direct three-charge bound. The full-H route requires more than the short matrix-unit computation: a common invariant domain for the actual Q, Q† and Hamiltonian, compact/eigenstate or spectral closure, and identification of the representations. The free-sector pictures labelled single scalar/single fermion do not certify sharpness on gauge singlets: a lone adjoint quantum is not itself a relative SU(N) singlet. A lower bound may still hold. A full rank equality p(N) cannot follow from constant rank without separate small-coupling recovery/initial count; upper bound alone suffices here.
6. Gemini's existence-via-tightness comments describe the OpenAI mass-deformation route. Our FIXED52 proof is a separate proposed local Lean lower bound and this comparison does not require duplicating tightness.

## New finite-vector improvement (A)

Let P be an orthogonal projection of rank <=2, and suppose g||(1-P)z|| <= ||Dz|| on the selected graph. Let e1,e2 be orthonormal, E their span projection, w unit in Dom D, z_i graph approximants. Write d_i=||e_i-z_i||+||D z_i||/g; eta=(d_1²+d_2²)^(1/2); rho=||Ew||; r=||Dw||². Thus ||(1-P)e_i||<=d_i and sum_i||Pe_i||²>=2-eta².

Take any orthonormal basis v_j of ran P, length s<=2. Interchanging finite sums gives

    sum_j ||(1-E)v_j||² = s - sum_i ||P e_i||² <= eta².

For z in E-perp, Bessel/Cauchy gives ||Pz||²=sum_j |<v_j,z>|² <= eta²||z||². Contractivity on Ew yields

    ||Pw|| <= rho + eta sqrt(1-rho²) <= rho+eta.

On the other hand ||Pw||² >= 1-r/g². Thus rank <=2 forces

    1 <= r/g² + (rho + eta sqrt(1-rho²))²
      <= r/g² + (rho+eta)².                              (*)

This is a direct projection proof; no mixed energy inner products, graph membership of e_i, or invertible Gram matrix needed. It complements the earlier Bessel inequality. For g²=2, r<=3/2, d_i<=1/8, rho<=1/4, we have eta<=sqrt(1/32)<3/16, so the rightmost side is <=3/4+(7/16)²=241/256<1. This increases the earlier demonstrated overlap allowance from 1/16 to 1/4 at these truncation tolerances. At eta=0 the necessary inequality is exactly r/g²+rho²>=1; hence the sharp limiting threshold for r=3/2 is rho=1/2. No improvement to R1 or R2 energy constants is required.

Test of Gemini's iff: let the Gram matrix G on e1,e2,w have only off-diagonal entry a=<e1,w>, and q-matrix E_q=diag(0,0,3/2). They are realizable by w=a e1+sqrt(1-a²)e3 and nonnegative form (3/2)/(1-a²) times projection onto e3. For a=(n-1)/(2n), the maximum quotient is (3/2)/(1-a²)<2 for each n yet the overlap limit is 1/2 exactly. If a=1/2 identically the quotient is 2; if a>1/2 it exceeds 2. This tests G4's Ingredients 3–4 alone, NOT the simultaneous rank/gap assumptions. Alternating a=3/4,r=1/2 and a=0,r=3/2 gives both quotients <2 although separate limsup comparison fails.

Reproduction: `python check_overlap_review.py` (stdlib only). Lead run output:
```
Overlap boundary, anticorrelated limsups, and rational tolerances checked.
Improved finite-test upper bound: 241/256 ; contradiction margin: 15/256
```
The proof of (*) is paper-level; Python checks only the rational arithmetic and controls.

## Reusable bridge to the alternative full singlet route (conditional)

If ChatGPT §9.3's selected/simultaneous kernel equality is bound, and the full averaged form H is rotation-invariant, its common kernel K is invariant under Spin(3)xSpin(6). On a fully singlet smooth core vector f, the rotation expectation is zero, so q_H(f)=||D_u f||². By suitable graph/form closure this equality persists on the singlet form domain. P_K preserves the singlet space; the selected charge gap therefore gives the full singlet form gap 2 above K intersect singlets. This is an alternative way of obtaining Gemini's singlet threshold without separately formalizing the entire su(4|2) representation theory; it is not needed to finish the selected-charge proof and does not construct a full-singlet trial.

## Next mathematical work

1. Formalize generic closed-range gap, kernel transport and finite-vector projection lemma (*) as reusable mathematics. Keep finite constants as examples. Independently bind R1 on the literal core, then graph, torus and parity; use archived independent scripts without duplicate computation.
2. Complete the narrow R2 analytical work first if any heavy proof budget is at stake: corrected lift with an actual compact chart support, one fixed good cutoff, pointwise-in-g chart overlap and Cauchy tail estimates, Haar projection norm and support. No uniform-in-cutoff limit needed. R2 remains the decisive risk: neither Claude nor Gemini supplies a full independent proof.
3. Formalize only the small-h rank-UPPER inequality on the two wells. Reuse existing exact Hessian/fermion frequency computations, moment-free cutoff and massless rotation invariance. Chain through the finite mesh; compose with the separated vector using (*).
4. Keep existence replay separate. Only report exactly one after both bounds on literally the same physical operator. No claim about a massless gap, uniqueness for other ranks, or physical validity.

The three reviews are complementary, not three full independent certifications. No Lean run, qualification, or gate in this synthesis. No change to main.
