# Sharper pointwise Hardy bound and reduced scalar certificate

2026-12-29 Pacific. Lead continuation of the [Assistant angular result](../zero-modes-claude-angular-20261229/ANGULAR_HARDY_LEAN_2026_12_29.md) (L, integrated at `f67601522459d913ba9fc077afe42f403ce5d15a`). New evidence A+C (analytical derivation plus exact integer/rational computations). No new Lean elaboration, no literal fermion contractions or qualification. No unconditional zero-mode existence theorem. The existing `AngularEndpoint.kernel_of_seven_thirds` remains L; its generic consumer `kernel_of_ratio` is available for any nonnegative K with `ColumnBound K`.

## 1. Main result of the follow-up

The Assistant's suggested sharper profile can be proved using a quadratic matrix identity of the literal gamma coefficients and rank-nullity, **without** proving the characteristic polynomial, comparing trace powers, diagonalizing the full rank-8 block, or reusing the degree-six angular rule. Its **first** angular moment already suffices for K < 23/10. This is deliberately not the best possible constant. No additional Hardy-constant optimization is necessary for the reduced trial below.

## 2. Identity at every configuration (C + elementary polynomial extension)

Use `ChargeProjectors` literal real symmetric projectors P0, P1, P2 of ranks 6,8,2; n_j=4P_j. Let G_k be the actual gamma matrix, D=Σ_{t=0}^3 G_{2t}G_{2t+1}, B=-D². `P_poly` identifies P with the given polynomials of B. For a single spatial 9-vector x, define

    U(x)=Σ_{k<8} x_k G_k
    T=Σ_{k<8} x_k², s=x_8²
    C_k=Σ_t c(t,k)   (integer 112 times tau coefficient)
    C(x)=Σ_k x_k C_k.

The existing `Y_plane`, `γ_entry`, `P_poly` bind these to the actual original model, but the new identities themselves have not been elaborated in Lean.

I checked the following in integer arithmetic using the pinned literal gamma blob (not fitted random traces):

    P1 U(x) P2 = U(x) P2
    P1 C(x) C(x)^T P1 = (25T+16s)P1 +144 U(x) P2 U(x)^T.

The first equality is linear: check for eight transverse gamma basis vectors. For the second, using integer n=4P (Lean's `ChargeProjectors.n`), the equivalent convenient form is

    n1 C(x) C(x)^T n1 = 4(25T+16s)n1 +576 U(x) n2 U(x)^T.

Both sides are homogeneous degree-two polynomials in 9 real variables. Check the nine e_i and 36 e_i+e_j, i<j: diagonals and mixed coefficients are thereby determined exactly, so the identity holds for all real x. This is an exhaustive coefficient check, not an extrapolation from generic values. `factor_check.py` performs the checks with integer matrices, verifies the ranks, mutually orthogonal projection laws (scaled to integers), transverse image identities and the transverse Clifford relations. It checks both forms of the identity, and also P0 L P0 and P2 L P2 from the previous report. Wrong 143 instead of 144 and wrong transverse gamma mixed sign are rejected (six mixed points reject the latter). The source is Git blob `b9b8192055c70f0d001d7982669b9823c55562ed`.

Lean route: define integer coefficients using the existing n, c, e1 declarations; show the diagonal and polarized mixed coefficient identities with `decide +kernel` (split into small tables if needed); then prove the generic polynomial expansion and cast to real matrices. No Fock computation. Do not replace the original Lean gamma matrices by an unrelated representation. The checked projector construction from D is tied to the literal P by `P_poly`, already proved. The compact n identity is preferable to a 4th power trace calculation.

Optional Clifford-only explanation: C(x)= (9/2)U(x)D−(5/2)D U(x)+2x_8 G_8D. For transverse gamma, D-eigenvalues differ by ±2i; U sends the |D|=2 subspace to |D|=0 and |D|=4. On the source-to-target components P0→P1 and P2→P1 the absolute coefficient factors are 5 and 13, respectively; on P1→P1 the axis coefficient is 4. With U²=T I, the difference 13²−5²=144 yields the identity. This is explanatory; the finite coefficient route above does not require proving this weight description.

## 3. Rank-two subspace yields the sharper profile

For the original 9×3 configuration X with colour columns x_A, add the three identities. Set r²=‖X‖², s=Σ_A x_(8,A)², T=r²−s, L=Σ_A C(x_A) C(x_A)^T, E=Σ_A U(x_A)P2U(x_A)^T. Then

    P1 L P1 = (25T+16s) P1 +144 E.

E is PSD, its image lies in im P1, and rank E ≤ 3·rank(P2)=6 by rank subadditivity (each term has image in U(x_A)(im P2)). Thus within the 8-dimensional real im P1, ker E contains a 2-dimensional subspace. Choose any orthogonal rank-2 projection J onto such a subspace; H=P1−J is an orthogonal rank-6 projection. J and H need not be uniquely chosen or measurably selected, because the resulting inequality is pointwise and its right side does not involve J,H.

Let a0=25T+16s. Then J L J=a0 J and tr(J L J)=2a0. The existing exact table `Y_proj_sq` gives tr(P1 L P1)=488T+128s, hence tr(H L H)=438T+96s=6(73T+16s), using J+H=P1 and JH=0 (cyclic trace annihilates cross blocks). Do NOT assume P0,L,P1 all commute or cross blocks vanish. For P0 and P2 keep the original trace table tr(P0 L P0)=486T and tr(P2 L P2)=2T+128s. These trace expressions, not the full spectral decomposition, suffice.

For any real orthogonal projection R of rank d, `ProjectedNorms.xi_point` gives the projected Xi squared sum d r²‖v‖²/2. `ProjectedNorms.mix_clifford_norm` and `ChargeProjectors.Y_plane` give the tau squared sum tr(R L R)‖v‖²/(2·112²). No state-dependent norm terms hidden in this expression; CAR gives the same scalar for every v. Apply `GroupedPairing.pairing_le` (generic finite list decomposition, inspect its signature) or its Cauchy–Schwarz proof to the four orthogonal projections P0,J,H,P2 summing to identity, for each X separately. Hence

    2 |Σ_a ⟨Xi_a(X)v, tau_a(X)v⟩|
      ≤ r²‖v‖² h₂(y)
    h₂(y)=[54√(1−y)+2√(25−9y)+6√(73−57y)+2√(1+63y)]/112,
    y=s/r², 0≤y≤1 (at X=0 the left side vanishes).

This is exactly the Assistant's proposed profile, using rank-nullity instead of a spectrum-matching argument. No off-block issue and no measurable choice needed.

## 4. First moment alone reaches 23/10

For f=the fixed highest-spinor combination of a covariant gauge-invariant column, let the finite positive measure be dμ = w² r²‖f‖² dX, mass I0. HBD59 (original ninth-axis moment, already imported by `AngularHardy.charge_part`) gives ∫y dμ=I0/9. Then each affine nonnegative L(y) satisfies

    ∫ √L(y) dμ ≤ I0 √L(1/9)

by ordinary Cauchy–Schwarz (case I0=0 is trivial), with no sphere integration, cubic majorant, rank-three cubic trace theorem, or Jensen machinery. The factor cutoff correction is ≤ I0 h₂(1/9). The cap is especially simple:

    h₂(1/9) = (5√2+3√6)/14 ≈ 1.0299669314 < 103/100.

Exact rational proof: √2 < 707107/500000, √6 < 244949/100000; square both positive upper bounds. Their weighted sum is 720977/700000 < 103/100. Reuse S = 5/14 + 1/√7 < 183777/250000 from AngularScalar. Then

    K ≤ (2 S_up/(2−103/100))²
      = 33773985729/14701562500
      ≈ 2.29730586317 < 23/10.

`scalar_bound.py` verifies all comparisons exactly, including strict final margin. **Recommended Lean shortcut:** use pointwise affine bounds √u ≤ (u/q+q)/2, a consequence of (√u−q)²≥0, with q = (943,4899,8165,2828)/1000 for the four roots in order. Their sum gives h₂(y) ≤ a+b y with exact a=16841146385779/15904819056000, b=−98508975/378686168. Thus ∫ bound = (a+b/9)I0, and a+b/9=5460479278593/5301606352000 < 103/100 by exact comparison. This avoids even L² Cauchy integration; the integrated method above is an independent check. All rational comparisons are in scalar_bound.py. The existing bound d≤2S√(ea) is unchanged. Absorb as in AngularScalar, compress via HBD68B/C to the column norm, and use `AngularEndpoint.kernel_of_ratio`. Need establish `ColumnBound (23/10)`; the generic graph and consumer are already done. No new endpoint argument. A higher-order angular average could further improve K, but is not needed here.

## 5. Simpler trial and narrower source-certificate scope (C on inherited data)

Using the scalar-family IBP from [previous note](SCALAR_FAMILY_ANGULAR_HARDY_2026_12_29.md), keep a single averaged Gaussian in each parity (no signed profile mixture). Transverse widths 151/50 (even), 147/50 (odd); common longitudinal 29/20. Keep only eleven of sixteen archived homogeneous sections. A bounded greedy search at those widths proposes the support (floating eigensolver), then evaluates each retained candidate using exact rational arithmetic. This is not a global search or exclusion theorem.

| max degree | sections | original source rows | A/M | conditional floor 1−(23/10)A/M |
|---|---:|---:|---:|---:|
| 14 | 11 | 41 | 0.4326728314790368 | 0.00485248760 |
| 16 | 11 | 41 | 0.43135727746325203 | 0.00787826183 |

Both pass 10/23 but fail 3/7. Previous 16-section two-profile mixture still has larger slack ~0.0155312 at 23/10. Degree-14 support (original width, degree): (0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,4),(1,5),(1,6),(1,7),(1,8). Degree-16 uses a different 11-section support, recorded separately. All coefficients, radial powers and dilation are frozen exactly in the adjacent trial JSON files, in the same convention as earlier queries. Zero profile mixture coefficients in the JSON let the existing general verifier operate unchanged. Each reduced candidate uses original section degree ≤8, multiplied by scalar powers of r², so only the scalar integration needs higher degree, not the literal fermion contractions.

The support scan stopped when the best ten-section deletion proposal was ~0.438434 (degree14) and ~0.436862 (degree16), both above 10/23. It does not rule out another ten-section trial, other shape parameters or different search routes. Full proposal records retained. Exact independent five- and seven-family summations agree for **both** fixed trials with positive mass; reversing odd parity yields ratios ~584.416214 and ~584.465632, respectively. Same underlying frozen coefficients and MGF integrator; no independent source reconstruction.

For either chosen 11-section trial, the exact retained record count is:

| scalar family | selected archived pairs | selected nonzero coefficients |
|---|---:|---:|
| mass | 36 | 191 |
| y | 30 | 180 |
| v | 30 | 195 |
| tau | 36 | 147 |
| beta | 61 | 322 |
| t / nu | 0 | 0 |
| total | 193 | 1035 |

Original archived seven-family data have 4111 nonzero coefficients. Thus the **number of retained nonzero entries** is approximately one quarter of that original total; this is not a measured Lean runtime reduction. `certificate_scope.py` gives the exact source pair and original row labels, using the same-parity and cross-parity rules and the scalar-only formula; it does not certify zero coefficients, unisolvence, actual source identities or cost. The omitted families are not required for this alternative weighted identity once the analytic IBP is proved. To certify changed trial, prove the scalar IBP/parity and admissibility in Lean, and then certify the needed actual source evaluations/appropriate bounds. No new contraction job was launched. Obtain a native cost estimate for the selected certificate versus full original trial before committing to large O5 runs. The original 52-row endpoint remains available and has far more slack, so avoid committing to the new route without benchmarking.

## 6. Next assignment

Formalize the coefficient factorization, generic rank-nullity pointwise split, first-moment cap and `ColumnBound (23/10)` using the existing Lean donors. The proof uses no new rotation averaging machinery. If successful, stop optimizing K and bind the five-family trial analytically and in Lean; use scope list to design the smallest native source proof; do not claim empirical coefficient entries are formal premises discharged. Degree-14 and degree-16 trial choices allow a trade between scalar integration effort and slack. No gate proposed, no qualification change. The driving objective is a normalizable nonzero zero-energy eigenvector.


## December 29 — local Lean integration (L), cost comparison

[Assistant report](../zero-modes-claude-reduced-20261229/SHARP_HARDY_AND_REDUCED_TRIAL_LEAN_2026_12_29.md) at `1977a7deb7aac2336c3754c3c0c4576f1c6f14a9` integrated unchanged. All 13 Lean source SHA-256 digests match the reported receipt; 29 printed roots use standard axioms, 13 leanchecker exits 0 and 18 controls rejected according to the receipt; 721 checkout donors reused. No independent Lead Lean run. `SharpFixed52.kernel_of_literal_margin` reduces the original trial to the strict `23 literalA < 10 literalMass`; actual inequality open. Source-less archived GlobalAudit/GlobalConsumer are needed for this literal endpoint, not SharpHardy or ReducedSource. Reduced degree14 energy/mass identities and the 193-record scope are local Lean, conditional numerical evaluation; source identities, scalar integral inequality and physical domain/Haar binding remain open. Cost model 7476 vs 5532 operator applications (not measured); both use all 12 cores and the same expensive fixtures for shared families. Original trial slack 0.13868 vs 0.00485. Return to original trial, stage bounded source-binding pilot on shared inexpensive records; no full O5 run, no new Q.
