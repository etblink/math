# Projected charge Hardy improvement and a 50-row existence witness

December 29, 2026 Pacific. Mathematics Project Lead; baseline `e1e24b612f8ff916399a871bcdddfc70e3a15f3a`. **A+C**, no Lean run, no outside reading, no qualification or new gate. The finite matrix identities and rational witness comparisons are exact; the functional-analytic assembly below is a proposed analytical improvement to the existing proof, not a machine-checked endpoint. Existing Q results stand.

## 1. New sufficient constant

For the same original paired relative SU(2) model and same regulated spinor-column Hardy problem, replace the aggregate Cauchy–Schwarz estimate by three projected ones. The proposed improved constant is

    S = 5/14 + 1/√7,
    K_new = (2S/(2−√2 S))² ≈ 2.3434520422 < 47/20.

The previously qualified constant is (36+8√14)/25 < 66/25. If the improved Hardy estimate is established on the original second-charge graph, the generic weighted range endpoint gives the sufficient unregulated criterion

    47 A < 20 M,

where M is trial squared mass and A is the r-weighted joint charge squared norm divided by 16. No unweighted energy numerical evaluation is needed in the zero-regulator limit (finite unweighted energy and weighted graph approximation still required).

The existing FIXED52 trial has A/M≈0.3744878271. The new constant would give squared kernel overlap ≥0.1224057368; using the simpler rational bound 47/20 gives ≥0.1199536063. This is conditional on the source coefficient audit and the analytical proof below. The new threshold 20/47≈0.4255319, or 1/K_new≈0.4267209, compares to 25/66≈0.3787879. The old audited numerical proof, its qualified endpoint and its narrower overlap bound are not replaced as evidence.

## 2. Exact coefficient partition on the charge index

All notation uses the literal G2/G14/G16/G39 definitions, and not an altered charge. Let Γ_k be the 16×16 real symmetric gamma matrices, let D=Σ_{t=0}^3 Γ_{2t}Γ_{2t+1} and B=−D². These are matrices on the 16-dimensional **charge index**, not on the 2²⁴-dimensional fermionic state. Define real symmetric projections

    P0=(B−4I)(B−16I)/64,
    P4=B(16I−B)/48,
    P16=B(B−4I)/192.

Using the literal gamma source blob b9b8192055c70f0d001d7982669b9823c55562ed, the exact check verifies idempotence, pairwise orthogonal ranges, sum I, and ranks 6,8,2 respectively; no floating diagonalization is used to certify the projections.

Let C_k=112 times the coefficient of x_(k,A) in the four-plane sum of the corresponding originalHardyY matrices, where A is any color. In the literal G2 definition, each plane contributes 7Γ_j if k=i, −7Γ_i if k=j, and 2Γ_kΓ_iΓ_j otherwise. The short formula is

    C_k = 2Γ_k D + 5 Γ(J e_k),

with J e_(2t)=e_(2t+1), J e_(2t+1)=−e_(2t), J e8=0. The direct literal and short formulas agree exactly. For p=P0,P4,P16 verify the symmetric coefficient identity

    (tr(p C_k C_lᵀ)+tr(p C_l C_kᵀ))/2
      = δ_kl · (a_p if k≠8 else b_p).

The projected trace uses the projector on the **row/charge** index; replacing it by a projector on the fermion carrier would not be the same assertion.

| p | rank d_p | a_p | b_p | q_p=(8a_p+b_p)/(2·112²·9) | d_p q_p |
|---|---:|---:|---:|---:|---:|
| P0 | 6 | 486 | 0 | 27/1568 | 81/784 |
| P4 | 8 | 488 | 128 | 1/56 | 1/7 |
| P16 | 2 | 2 | 128 | 1/1568 | 1/784 |

In particular Σq_p=1/28, recovering the existing G39 coefficient exactly. Summing the square roots of the last column gives S above. Sign reversal of the triple term, its deletion, the changed vector coefficient and a false rank are rejected by the finite script. All 81 pairs of spatial coefficients in each group are checked. The ranks, moments and rational bounds are recorded in [projected_hardy.json](projected-hardy-20261229/projected_hardy.json).

## 3. Regulated inequality: preserve the three charge groups

Take a paired rotation-intertwining smooth column η, with each η_a on the gauge-invariant core, as in HBD68D. Let f=Σ_a v_a η_a with v the four-plane highest spinor supplied by HBD67A/B. In this paragraph use w=(r²+ε²)⁻¹, a=∫w‖f‖² and e=coreForm(f). Define Iw=∫w² r²‖f‖²≤a. Here a is a reciprocal mass, not the weighted trial energy A. HBD59 gives ∫w² Σ_A x_(8,A)²‖f‖²=Iw/9 for this actual f. No individual off-axis moment or new isotropy theorem is required.

For any one of the real orthogonal projectors p, write pQ, pΞ, pτ for matrix multiplication on the real charge index of the lists Q_α, Ξ_α, and the summed τ_α. Each expression below acts on f; w is scalar multiplication.

1. **Charge:** Σ_α‖(pQ)_α f‖²=d_p e. On the physical smooth core all Q_α have the same square H (CSQF2 / CSQE0) and the closed charges anticommute (CELL1), so Re⟨Q_α f,Q_β f⟩=δ_αβ e. In using the common domain, a gauge-invariant smooth core function belongs to D(H) and its charge outputs belong to the common charge domain. Expand the finite sum using pᵀp=p; the imaginary skew entries cancel because p is real symmetric. No assertion of equal charge norms off the physical core is used.
2. **Xi:** Σ_α‖w(pΞ)_α f‖²=(d_p/2) Iw. For any real charge polarization u, the principal-symbol norm is r²‖u‖²‖f(x)‖²/2 by the normalized Clifford relations; sum over the rows of p, whose squared norms sum to tr(p). This generalizes the basis-vector X0 norm without changing its normalization.
3. **Tau:** Σ_α‖w(pτ)_α f‖²=q_p Iw. Each projected row is a real Clifford-linear combination of Majoranas with τ coefficient Σ_k x_(k,A) C_k/112. Its squared norm is half the real coefficient squared norm times ‖f(x)‖² by G15/CliffordLinear. Summing rows uses pᵀp=p, and summing colors has no cross-color terms in the squared coefficient norm. The table of symmetric trace coefficients gives ((a_p (r²−s8)+b_p s8)/(2·112²))‖f(x)‖², s8=Σ_A x_(8,A)². Integrate after multiplying w² and use exactly the HBD59 identity. This is why the stronger individual diagonal/off-diagonal moment statement is unnecessary.

The mixed charge-tau term d and cutoff correction c in HBD60/HBD68A obey the literal equality d=2a+c from the four-plane generator eigenvalue 2. Since Σp=I and every p is self-adjoint idempotent, both pairings equal the sum of their within-group pairings. By separate Cauchy–Schwarz,

    d ≤ 2 Σ_p √(d_p e q_p Iw) ≤ 2 S √(e a),
    |c| ≤ 2 Σ_p √((d_p/2) Iw · q_p Iw) ≤ √2 S a.

The second estimate uses the exact G18HBD41 pairing c=2 Re(i Σ⟨wΞ_α f,wτ_α f⟩); it does not change its sign or take the real part before multiplying by i. Combining gives (2−√2 S)a ≤ 2S√(ea). The coefficient on the left is positive. If a=0 the bound is immediate; otherwise square and divide by a to get a≤K_new e, uniformly over ε>0.

The script checks S<7352/10000 and √2<14143/10000 by rational squaring, and (2⋅7352/10000/(2−(7352/10000)(14143/10000)))²<47/20 exactly. It likewise checks lower scalar bounds implying 1/K_new<43/100. The floating values are illustrative, not premises.

## 4. Transfer and exact Lean boundary

HBD68C reciprocal-mass and energy compressions transfer the estimate from the nonzero highest-spinor combination to each column. HBD68D's simultaneous graph-limit proof works for arbitrary nonnegative C and the original gauge-invariant covariant core approximants. The qualified HBD58/HBD68E-independent chain supplies these approximants for charges of rotation-fixed Hamiltonian-domain states; in particular the actual diagnostic declaration `original_fixed_second_charge_smooth_covariant_graph_near` in `lean/diagnostics/P3AuxHardyG18HBD58OriginalFixedSecondChargeSmoothColumnsAudit.lean` explicitly provides a family of `pairedGaugeData.invariantCore` and `PairedSmoothColumnIntertwines`. The HBD68D and HBD68E diagnostic consumers are `original_fixed_second_charge_regulatedHardy` and `original_fixed_aggregate_regulatedHardy`. Thus on such a state u the proposed same regulated bound is

    ‖reciprocalWeightedChargeColumn(Q u)‖² ≤ 16 K_new ‖H u‖²,

where the left means the HBD68E aggregate reciprocal-output expression of the original Hilbert charge column (not a second application of Q). Apply the generic RD1A `original_kernel_of_weighted_hardy` with the existing physical Haar projection, K=47/20, and actual weighted graph, or its range-pairing proof for the projection floor. The existing HBD68E wrapper and BX literal endpoint fix their old constants and cannot simply be cited as proving the stronger inequality. Bind a new generic-constant consumer using the existing projection properties. Let ε↓0 using the BX small-regulator reasoning or the range estimate itself; for a normalized trial t, ‖P_ker t‖²≥1−K A/M. No spectrum gap or finite multiplicity at zero is assumed.

Precise nonduplicative local Lean targets:
- integer 16×16 projector certificate (use the existing source gamma entry theorem and rational casts, as in Claude's GammaFrame); ranks via trace, no full eigenbasis construction;
- generic projected finite-list norm/pairing identities, then literal tau moment formula (G2/G15 and HBD59); reuse original common-square and anticommutator core binding for projected Q energy;
- HBD68A three-group inequality only on gauge-invariant covariant columns; combine HBD68C compression and HBD68D graph limits; rebind generic RD1A endpoint with K=47/20. No need to alter earlier qualified declarations or rebuild O5.
- The original O5 literal margin remains native-open. The changed-trial binding would still be required for a reduced witness. First independently read this stronger estimate; do not launch a gate solely to test a new conjecture.

Pinned source names, all under `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/`: P3AuxHardyG2OriginalPlaneCoefficientTrace, P3AuxHardyG14OriginalCoreAnticommutatorCollapse, P3AuxHardyG15OriginalTauCoefficientNormReduction, P3AuxHardyG16FourPlaneIncidenceDiagnostic, P3AuxHardyX0OriginalXiNormAndCutoff, P3AuxHardyG18HBD39RegulatedChargeTauBound, P3AuxHardyG18HBD40RegulatedXiTauBound, P3AuxHardyG18HBD41RegulatedCutoffCorrection, P3AuxHardyG18HBD59SmoothColumnRegulatedMoments, P3AuxHardyG18HBD67AFourPlaneHighestSpinor, P3AuxHardyG18HBD67BHighestSpinorCoreGenerator, P3AuxHardyG18HBD68AHighestSpinorHardy, P3AuxHardyG18HBD68BReciprocalMassCompression, P3AuxHardyG18HBD68CCoreEnergyCompression, P3AuxHardyG18HBD68DSecondChargeHardyTransfer, P3AuxHardyG18HBD68EWeightedRangeEndpoint, BFSSRD1AOriginalWeightedRange. The transfers are read against their statements and prior audit; not an independent requalification of their entire import closure.

## 5. Consequences for the actual FIXED52 trial search (C, conditional on source audit)

Reuse the exact rational M,K,L,B matrices from [FIXED52 profile variation](FIXED52_PROFILE_VARIATION_2026_12_29.md), with original widths (29/10,29/20) and (87/20,29/20) and original common scale s=1. The frozen data are pinned at Git blob f3202ac72dbe63f572de3d72865295983c7b98f8. Manifest blob 1737fd8df46d561530ccc7b8cd3d7f3bc223148d verifies literal rows. The new witnesses discard both degree-two sections (0,2) and (1,2), removing exactly row labels 2 and 426; all other 50 rows remain, with group multipliers of denominator ≤50 or ≤200. No altered width or dilation, no raw occupation computations.

| candidate | sections | rows | A/M | overlap floor at K=47/20 |
|---|---:|---:|---:|---:|
| archived original | 16 | 52 | 0.3744878271 | 0.1199536063 |
| denominators ≤50 | 14 | 50 | 0.4177724676 | 0.0182347010 |
| denominators ≤200 | 14 | 50 | 0.4047209352 | 0.0489058023 |

Both reduced trials fail the old strict rational test and pass the proposed new rational test by exact fraction comparisons. All nine parity controls (discard either parity or reverse relative sign, three trials) are rejected. The 14-section trial comes from the exact same section basis used by the previous search, with rationalized coefficients chosen around a floating generalized eigenvector; the exact comparison does not rely on the eigenvector. Both parity components and degree-eight sections remain. Section-pair work falls from 256 to 196 (23.4%), not orders of magnitude. The much larger original-trial slack is likely better motivation for an enclosure or compressed residual certificate, but precision was not the dominant O5 cost in the earlier measurements, so **no native cost breakthrough claimed**.

Also an exact all-positive-scale certificate at q=43/100 rules out every trial supported on 13 or fewer archived sections at the original widths. Reuse the tangent/rounding/Bareiss method of certify.py; all 560 maximal 13-section principal subspaces are tested on the necessary intervals. On [0,2] 15 intervals suffice (8 full positivity, 7 all 560 subspaces); tail follows from Q(2), Q′(2), B positive. The rational bound 43/100 is larger than even the exact improved threshold 1/K_new. Thus 14 is minimal for this fixed-width section family under the new criterion (not a global bound on different profiles, row-level changes or other trials). Previous smaller-support exclusions for the old threshold remain valid.

## 6. Exact reproduction

From the repository root with Python 3, NumPy (tested 2.3.5), using a scratch output directory:

    DATA=research/computational/python-first-20261124/bfss-physical-implication
    W=research/zero-modes-20261223
    WORK=$W/projected-hardy-20261229
    git cat-file blob b9b8192055c70f0d001d7982669b9823c55562ed > /tmp/projected-gamma.lean
    python "$WORK/projected_hardy.py" /tmp/projected-gamma.lean "$W/fixed52-profile-search-20261229/gram.json" "$DATA/LITERAL_FIXED52_TRIAL_001.json" > /tmp/projected-hardy.json
    cmp /tmp/projected-hardy.json "$WORK/projected_hardy.json"
    python "$WORK/certify13.py" "$W/fixed52-profile-search-20261229/gram.json" /tmp/cert13_043.json
    cmp /tmp/cert13_043.json "$WORK/cert13_043.json"

All inputs are verified by Git blob hashes. The exact arithmetic check passed locally and the support certificate passed locally, but no Lean environment or original Fock contraction was run. The earlier MGF/source reconstruction certificate is not revalidated here; it is an inherited pinned input. The old-width ratio comparisons are C, the stronger Hardy estimate and the transfer are A. No new workflow, qualification or claim of external priority, and no consequence for physical validity.


## December 29 — projected estimate integrated in Lean (L)

[Assistant report](../zero-modes-claude-hardy-20261229/PROJECTED_HARDY_LEAN_2026_12_29.md), commit `df3dc4a25a953d25b258486cc588dc89a66af8a5`, exact parent `1a6986c3a509ed12a0959239e427468d0595e8ca`, integrated unchanged. Twelve additive files in one directory, no unrelated changes. All six Lean source SHA-256 digests match the local receipt (independently recomputed); 23 named roots use the three standard axioms, six leanchecker exit codes 0, 11 altered statements rejected without timeout. Donor reuse (696 of 697 checkout modules in final build); not a fresh clean replay or independent Lead Lean run. Five main files have a 517-module source closure outside Mathlib; the literal FIXED52 consumer also needs archived `diagnostics.BFSSFixed52GlobalAudit` and `diagnostics.Fixed52ExchangeChunks.WeightedIntegral` (artifact 17327040900, expiry listed 2027-03-19). Preserve or regenerate them before expiry. The archive's direct source-less import list is empty, not a claim that the full closure lacks archived modules.

Actual `ProjectedHardy.core_mixed` requires a gauge-invariant core function, four-plane generator eigenvalue 2 and the ninth-axis moment; `column_hardy` uses gauge-invariant covariant columns. `ProjectedEndpoint.second_charge` and `aggregate` transfer to the original domain using HBD58. `kernel_of_trial` gives a kernel member with squared norm at least 1−(47/20)‖z‖²/16 under normalized fixed trial and weighted-graph hypotheses. `kernel_of_weighted_ratio` gives existence conditional on positive mass, the actual weighted-output identity at every positive regulator, and 47A<20M. `ProjectedFixed52.kernel_of_literal_margin` discharges all but that strict literal inequality. It does not prove the inequality. `weaker` proves the old sufficient inequality implies the new one. The report uses the real-polarization common square directly rather than closed-charge anticommutation. The trace table is symmetric automatically. New estimate L; all Q results unchanged. Inherited values give 1−(47/20)(A/M)≈0.11995, vs 1−(66/25)(A/M)≈0.01135; the original audited regulated overlap floor ≈0.00445 is a separate comparison. The actual strict literal ratio is still not native-proved. No O5 contraction, gate or CI run here.
