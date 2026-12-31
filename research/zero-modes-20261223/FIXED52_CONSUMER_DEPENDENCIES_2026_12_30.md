# FIXED52 mixed core integration and consumer dependency reduction

2026-12-30 Pacific, Mathematics Project Lead. Baseline `3b3147cc9dc6b2b049fcadf06418eb74c4995e9f`. Assistant delivery `089109138d885207d8bc5750890c21fca3d8f92f`, from `2a7688e9ad615fd40a7dbc87e70f294347f556eb`. All 80 added paths in [the Assistant's delivery](../zero-modes-claude-mixed-20261230/MIXED_CORES_AND_RECORDS_2026_12_30.md) are integrated unchanged; the derivative computation published on main remains intact.

## What is integrated (L)

Read the literal `MixedRecords.O5_mass_all`, `MixedRecords.O5_y_all`: for section membership and every configuration, the original consumer's `rowPair Sn Un (originalTrialCore MP s₀)` and `rowPairY ... Yn` equal the corresponding frozen polynomial with N=1. All 256 ordered pairs per family, including 156 additional premises, are covered. The mass/yukawa proof uses direct array evaluation, not the 18-representative proof. The source-reduction and joint tensor results are also L, including the actual 10 Phi and 9 H3 coefficients, order of Phi, H3 prefactor 2640 and the signed/scaled 226-sector representation.

Lead evidence check: branch diff additive, 80 paths in the single new directory; all 62 Lean source SHA-256 digests match the local receipt, all 62 checker exits reported zero, 15 theorem controls and 2 data controls reported rejected, only the three standard axioms in the recorded traversal. Separately compared all 18 reported tensor digests with the Lead's prior joint_probe.json (18/18). These checks are not an independent Lean replay or an audit of every proof. The local candidate compile and checker ran on the first pass; the second reused the 62 candidate objects after a control-text ambiguity and ran the completed controls. All 896 checkout donors were reused. Two transitively source-less modules still require artifact 17327040900 (reported expiry 2027-03-19). The Assistant reports no workflow triggered; the Lead's workflow-list connector returned errors, so that specific assertion was not independently verified. No gate or new qualification is proposed or dispatched.

| Family | Native ordered premises | Open |
|---|---:|---:|
| mass | 256 | 0 |
| Yukawa | 256 | 0 |
| tau | 144 | 112 |
| beta | 136 | 120 |
| first four total | 792 | 232 |

The other three families remain A+C, not native. The seven-family reconstruction is complete (1312 archived records, counting symmetry as in the archive; 4111 nonzero coefficients). The native energy/mass margin and zero-mode existence remain unproved. Original FIXED52 with the local sharp Hardy endpoint is still the target.

## New analytical reduction: one directional derivative per unordered pair

For real pairings of the actual row sections P and Q, let M=Re⟨P,Q⟩ and N(P,Q) be the symmetric colour matrix in the consumer, formed from the vector ν(P,Q)_e=Re⟨P,∂_e Q⟩. At X write G=XᵀX; s=tr G, u=sum of the principal 2×2 minors, v=det G. The product rule gives
```
ν(P,Q) + ν(Q,P) = ∇M.
N(P,Q) + N(Q,P)
    = 2 M_s G + 2 M_u (sG-G²) + 2 v M_v I.
```
The right hand side follows from Xᵀ grad_X s=2G, Xᵀ grad_X u=2(sG-G²), Xᵀ grad_X v=2G adj(G)=2vI. All formulas are polynomial, even at singular or repeated G. Differentiate the already native mass equality, not the huge fermionic expression. This yields the reverse ν row and the self ν row (half of the right-hand side). Parity disposes of mixed-parity pairs after binding covariance/differentiability. Thus only 56 unordered same-parity off-diagonal pairs could need independent ν checks for the full consumer; the remaining ordered ones follow from these identities.

For t, the Ward decomposition or directly the skew-adjointness of Btn gives T(P,Q)=-T(Q,P), including T(P,P)=0. Its contraction trace vanishes, since the radial contraction of B_e is zero. Thus only the same 56 unordered same-parity off-diagonal slots need independent t checks, 54 of which have nonzero frozen coefficients. This does not make zero records proved by default. In nu, Euler homogeneity independently gives tr N(P,Q)=deg(Q) M(P,Q). The right-degree-one Ward reduction for the frozen beta normalization is beta(P,Q)=-8 M(P,Q); with the new mass theorem, the eight previously open such same-parity beta slots should follow via existing Ward donors. Bind this as a small native consumer corollary; do not promote it yet.

## Further reduction if the full tensor binding becomes expensive

This is an analytical aggregate route, not a new trial or a change of endpoint. Source read: BFSSFixed52KineticExpand.lean (kinPair), BFSSFixed52KineticBridge.lean (nuB_eq and prof_avg_l), BFSSFixed52CorrExpand.lean (corr_expand), BFSSFixed52ACorr.lean (t_piece), BFSSFixed52ASplit.lean (commonSPair), BFSSFixed52NativeABridge.lean and BFSSFixed52TrialRows.lean. In the actual 52-row trial, F_l depends only on width index (0 or 1), not homogeneous degree. Let F=F_l, Gp=F_r (Gp denotes a profile, not the Gram matrix), U=ν(P,Q), V=ν(Q,P). The two ordered pairs l,r and r,l, including the factor 1/2 of kinetic energy, contribute the combined cross term
```
Gp ∇F·U + F ∇Gp·V
 = 1/2 ∇(F Gp)·∇M + 1/2 (Gp ∇F - F ∇Gp)·(U-V).
```
For a diagonal pair use its single ordered term (half the two-pair expression). If l,r have the same width, F=Gp and the unknown antisymmetric difference drops out. For the t profile derivative correction, set b_e=Re⟨P,Btn_e Q⟩. Its two ordered terms before the common factor -1/16 are
```
(F ∇Gp - Gp ∇F)·b.
```
This vanishes at equal widths; its diagonal term vanishes separately. Only 32 cross-width, equal-parity unordered pairs are needed for these unknown differences/contributions (30 have nonzero frozen difference/t data in each case; zeros still require justification). This would avoid full same-width ν/t matrix premises if necessary, but requires a new aggregate consumer bridge and coefficient-wise comparison against the original aux assembly. Do not assume the reduced trial's one-profile-per-parity argument applies to the original two-width trial; it does not eliminate cross-width terms. Prefer the existing full consumer if the efficient array engine makes it cheap.

Beta also enters with symmetric profile weight F_l F_r, hence only the symmetric combination of reverse records is required in a weighted-energy-only bridge. This is not a pointwise beta symmetry claim. No claim that the remaining angular computations can be bypassed, and no change of the original literalA/mass definitions.

## Exact reproducible consistency check (C)

[consumer_dependencies.py](triangle-derivatives-20261230/consumer_dependencies.py) binds the three reconstruction receipts by SHA-256. Independently performs coefficient arithmetic (Python Fraction): 256 product-rule checks, 256 polynomial Euler checks, 256 skew checks, 256 radial trace checks, 32 Ward checks. [Output](triangle-derivatives-20261230/consumer_dependencies.json). Run from repo root:
```sh
D=research/zero-modes-20261223/triangle-derivatives-20261230
python "$D/consumer_dependencies.py" --root . | cmp - "$D/consumer_dependencies.json"
```
Same receipt successfully reproduced with locally materialized pinned inputs. These verify agreement of the exact computational data with the dependencies, not independent proofs of native equality. No new Lean was run.

## Next Assistant assignment

Work from the integrated main. Take nu/t/v and the small additional beta Ward corollary. Start with the actual definitions, reuse the array engine (bounded symbolic carrier, late N=2 binding), prove derivative of homogeneous section arrays and global colour covariance/shape; use the product-rule and skew reductions above before independent evaluations. For v prove the literal diagonal operator identity with both repeated-axis and occupation terms, retaining the normalization. Bind native all-pair premises to the original consumer; use the aggregate fallback only if measured cost justifies it. Do not repeat mass/y, source coefficient, tensor or parity work. Stop before expensive angular Tau/Beta evaluation, report cost and exact declarations. Keep source, receipt, controls and failures in one branch; no gate.

Lead will retain the separate angular-transition and minimum sufficient weighted-energy research. No qualification or existence claim.

## December 30 — shared angular calculation

[Angular block reduction](FIXED52_ANGULAR_BLOCKS_2026_12_30.md). The same four-block calculation reconstructs all 392 archived τ/β records. A second route recovers all 512 ordered entries from 20 τ and 30 β inputs plus the directional and moment data. Both incoming occupation levels matter. The ordered rectangular pilot agrees with sorted coordinates in the two largest groups. A+C only. No new native premises or gate. Finish ν/t/v before benchmarking the native angular calculation.
