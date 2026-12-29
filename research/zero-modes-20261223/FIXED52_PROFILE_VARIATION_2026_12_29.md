# FIXED52: profile variation and parity-resolved reduction

December 29, 2026 Pacific. Baseline `2732ae27e75e9d801d7bfc5058e6370a6c063f04`. Continuation of the [configuration inversion and scale test](EXTERNAL_WITNESS_SCREEN_2026_12_29.md). Evidence A+C (analytical plus exact finite arithmetic on previously audited section coefficient data). No Lean run, independent review, native O5 evaluation or qualification change.

## Main findings

- **Exact exclusion:** at the archived profile widths, every coordinate subspace obtained by deleting at least one archived section has weighted energy divided by mass strictly greater than 19/50 = 0.38 for every common positive dilation. This strengthens the earlier fixed-scale search in the [December 21 variational memo](../computational/python-first-20261124/bfss-physical-implication/FIXED52_SEED_PILOT_VARIATIONAL_AND_DECISION_SUFFICIENCY_2026_12_21.md). Even the sharper analytical Hardy constant cannot rescue a deleted section at those widths.
- **Positive result after profile variation:** a 15-section, 51-row trial passes the original regulated weighted test. Remove only section (0,2), consisting of literal row label 2. Rebalance each remaining section and vary the Gaussian widths. A simpler two-profile candidate with coefficients of denominator at most 1000 also passes. A second candidate uses multipliers in hundredths with four (in fact three distinct) parity-dependent transverse widths. These are new trials, not modifications to the qualified literal definition.
- **Scope:** a one-section reduction decreases ordered section pairs from 256 to 225 (12.1%). Maximal polynomial degree remains eight; no order-of-magnitude native O5 cost saving has been demonstrated. The 16-section span at the old widths is genuinely insufficient for this reduction.

## 1. Frozen inputs and split

Retrieved `BFSS_fixed52_final_analytical_audit_2026-11-28.zip` from the owner's saved archive. Its SHA256 was `74a5fb43a90cba07e124bc6594793be174689694d14b8e55734c058792743e42` and the ZIP CRC check passed. The reconstruction is now additionally stored as the original exact bytes at [reconstruction_13fit_2hold.json](../computational/python-first-20261124/bfss-physical-implication/local-exact/reconstruction_13fit_2hold.json), Git blob `aef623abeed41d60c3c5ce1462c26a4582364964`. The other inputs are the source-pinned [MGF integration](../computational/python-first-20261124/bfss-physical-implication/local-exact/audit_mgf_integral.py), literal trial manifest, and archived integral records. No new 2²⁴-dimensional occupation contractions were done. The independently reconstructed coefficient data retain their original evidence status.

For the original width/degree section polynomials P_i (with their literal row coefficients already included), multiply by profiles F_i(X)=sphere average exp(−tr[(a_i I−(a_i−b)nnᵀ)XXᵀ]/2). The common amplitude can be included or omitted. Each polynomial was already bound to the invariant seed and covariants in the [source audit](../computational/python-first-20261124/bfss-physical-implication/local-exact/FINAL_ANALYTICAL_AUDIT.md). Changing scalar profiles and section coefficients preserves both gauge and rotation equivariances on paper. All widths positive, so the resulting trial and literal charge outputs have Gaussian decay, weighted graph approximation by radial cutoffs follows as in that audit, and the exact mass is positive. Formal binding of the changed trial remains open.

Following the source audit, integrate four real symmetric matrices:
- M: mass;
- K: weighted derivative contribution (BA mass, tau, nu, t, beta);
- B: weighted quadratic-potential contribution (mass times u);
- L: weighted interference (y and v, including the coefficient −1/8 of v).

M, K, B are block diagonal by configuration inversion parity, L is off-diagonal. All these zero entries were checked exactly. Summing K+L+B reproduces the archived weighted energy and M the mass. The 12 individual block comparisons (four width pairs, three totals per pair) agree. For a common dilation s>0 and t=s³, mass stays fixed and the weighted ratio is

    cᵀ(K+t L+t² B)c / (cᵀ M c).

H_K, H_L, H_B use the same common integrand without multiplication by r² and without the three weighted integration-by-parts corrections. The unweighted ratio is s^(−2)cᵀ(H_K+t H_L+t² H_B)c/(cᵀMc). The regulator ε=1/4 thus adds H/16 after dilation.

For reference, original all-one section multipliers give K/M=147.1083251254, L/M=−293.7243211835, B/M=146.9904838852. Their residual is 0.374487827115822. This is literal cancellation between both parity components. The exact physical normalization and integration identities are inherited from the November audit, not newly formalized here.

## 2. All scales at the frozen widths

[certify.py](fixed52-profile-search-20261229/certify.py) is a rational positivity certificate, without a numerical sampling premise. Let Q(t)=K+tL+t²B−qM, q=19/50. Both M and B are certified positive definite. For each interval [a,b], c=(a+b)/2, the affine lower bound is Q(t)−(t−c)²B. It is enough to check this tangent at both endpoints, on either the full 16-space or all 16 principal 15-subspaces. On [0,2], 31 intervals suffice (17 full, 14 proper, deepest subdivision 11). For t≥2, Q(2), Q'(2), B are positive definite and the exact quadratic expansion proves the tail. Every smaller coordinate subspace is contained in a 15-subspace.

Each positive-definiteness check uses an exact positive rational diagonal congruence and entry rounding down to integer units 2^(−80). The matrix norm of the rounding error is at most n units, so subtract nI in integer units to obtain a Loewner lower bound. Integer Bareiss leading pivots certify positivity. The synthetic 2×2 indefinite and negative controls are rejected. The all-one direction at the frozen scale is strictly below q. The interval proof therefore cannot exclude it. A numerical sketch of the best 15-section ratio gives 0.3800928669 (old fixed-scale 0.3801254221). The global bound is exact 0.38, not the numerical estimate.

## 3. Varying the Gaussian shapes

The same homogeneous polynomial records can be integrated for arbitrary positive a_i with a shared b. No extrapolation of a polynomial in widths is used. Recompute the analytic Gaussian integral for each pair with those widths, using the same exact MGF moments. The rational identity in the November audit allows different a and c as long as b is common; hence all pair integrals have the same omitted normalization. The baseline reproduces every split matrix entry, and the final replay also checks every original width-block integral. The section degree and parity choose the width in the order (a0 even, a0 odd, a1 even, a1 odd, b). All shape parameters, multipliers and the physical dilation s are rational.

| Candidate | A/M | H/M | (A+H/16)/M | Lower bound on squared kernel projection |
|---|---:|---:|---:|---:|
| Original 52 rows (historical) | 0.37448783 | 0.04183392 | 0.37710245 | 0.00444954 |
| 51 rows, two widths, multipliers in thousandths | 0.37389281 | 0.04207723 | 0.37652264 | 0.00598024 |
| 51 rows, parity-dependent widths, multipliers in hundredths | 0.37504259 | 0.04161876 | 0.37764377 | 0.00302046 |
| 51 rows, best regulated candidate verified here | 0.37275961 | 0.04148473 | 0.37535241 | 0.00906964 |

The criterion is qδ < 25/66 with squared projection at least 1−(66/25)qδ by the previous analytical range argument. The exact values are in [witnesses.json](fixed52-profile-search-20261229/witnesses.json), including all section multipliers and rational s. The best unregulated value after shape change is approximately 0.3727596135. The actual regulated verification uses rational s=997751/1000000. For the simpler candidate use a0=29/10, a1=43/10, b=29/20, s=999/1000. Compared to the earlier 52-row trial, this changes only the second transverse width, section multipliers, one row and one common dilation. For the coarser coefficient candidate, the two parity widths of the second profile are 43/10 and 21/5, with s=499/500. Section multipliers in hundredths do not mean original large row coefficients are small.

The exact replay checks strict rational comparison, and rejects three controls for each candidate: reverse the relative parity sign, discard the even part, discard the odd part. It does not establish source polynomial identities afresh. In particular the qualified BX implication applies to its fixed literal trial. To use changed profiles in Lean requires its generic weighted graph/range donor and a new source binding. The 51-row evidence remains A+C conditional on the previously audited source identities, with native O5 unchanged.

## 4. Further negative search

At the best 15-section shape, all 120 possible drop-two supports were searched locally in the common dilation variable. The best was deletion of (0,2) and (1,2), with unregulated ratio about 0.39587009. A bounded coordinate search and two local quadratic-model updates on this support led to a best exact evaluated unregulated ratio of about 0.38028046, still above 25/66 even before adding the nonnegative H/16. The individual trials are retained in width_search_14.json, width_newton_14.json and width_newton_14_2.json. This is a bounded numerical proposal search with exact evaluation, and does not prove all 14-section choices fail at other widths.

## 5. Reproduction

Run from the repository root with Python 3 and, for the optional search only, NumPy/SciPy. No Lean installation needed.

```sh
DATA=research/computational/python-first-20261124/bfss-physical-implication/local-exact
WORK=research/zero-modes-20261223/fixed52-profile-search-20261229
python "$WORK/replay_exact.py" "$DATA" "$WORK/witnesses.json"
python "$WORK/extract.py" "$DATA" /tmp/fixed52-gram.json
cmp /tmp/fixed52-gram.json "$WORK/gram.json"
python "$WORK/certify.py" /tmp/fixed52-gram.json /tmp/fixed52-cert.json 19/50
cmp /tmp/fixed52-cert.json "$WORK/cert_038.json"
```

These commands replay the exact arithmetic and the rigorous exclusion. The MGF implementation and its input blob pins are checked. The optional search uses floating generalized eigenvectors to propose rational coefficients, then evaluates those coefficients exactly. Search records preserve failed candidates. Run in a separate scratch directory to avoid overwriting recorded evidence.

```sh
export OPENBLAS_NUM_THREADS=1
python "$WORK/scan.py" "$WORK/gram.json" /tmp/scan.json
python "$WORK/widths.py" "$DATA" "$WORK/gram.json" /tmp/width_search.json
python "$WORK/width2.py" "$DATA" "$WORK/gram.json" unused /tmp/width_search_14.json
python "$WORK/width_newton.py" "$DATA" "$WORK/gram.json" /tmp/width_search_14.json /tmp/width_newton_14.json
python "$WORK/width_newton.py" "$DATA" "$WORK/gram.json" /tmp/width_newton_14.json /tmp/width_newton_14_2.json
python "$WORK/verify_witness.py" "$DATA" "$WORK/gram.json" /tmp/width_search.json best15 /tmp/verified15.json
python "$WORK/simplify.py" "$DATA" "$WORK/gram.json" /tmp/width_search.json /tmp/simplified.json
```

Routine result differences in floating minimizers are possible. Reproduction of the fixed rational witnesses does not depend on the optimizer. No global exclusion for varied Gaussian widths has been proved. Native qualification remains deferred. Continue investigating structural alternatives to reduce O5 cost, rather than launching another full gate for a one-section saving.
