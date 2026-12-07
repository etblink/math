# FPQ-1F — reviewed analytical route and narrow native candidate contract

2026-12-06 Pacific. **DRAFT_CANDIDATE / SOURCE_REVIEWED / NOT_ELABORATED**. Parent FPQ-1E: d1b5657e1e2c248fa91be82d966252879ea5f23f. Keep FPQ-2 reserved for the original unbounded-operator donor track defined in the intake; this is a continuation of FPQ-1, not a new physical gate. Scoped analytical release and owner-authorized research branch only. No production Lean-tree staging, no workflow activation, no CI dispatch, no change to canonical main. Do not treat draft source or tests as qualification.

## 1. Eliminate an unnecessary analytic dependency

In finite-dimensional real inner-product E, let A,B,X be endomorphisms with operator norm, and suppose <u,Au> >= a and <v,Bv> >= b for all respective unit vectors. The lower bound

    (a+b) ||X|| <= ||AX+XB||

does not require that A and B commute, nor even their self-adjointness given the stated quadratic lower bounds. For X=0 it is immediate (also covers the zero-dimensional space). Otherwise maximize ||Xv|| on the compact closed unit ball. The maximum equals s=||X|| by the unit-vector characterization of the operator norm and is positive. Thus the maximizer has norm one. Put u=Xv/s. Then ||u||=1 and Xv=su. The adjoint norm equals s, so ||X* u||<=s, while <X* u,v>=<u,Xv>=s. Consequently ||X*u-sv||²<=s²-2s²+s²=0 and X*u=sv. Taking the single bilinear evaluation,

    <u,(AX+XB)v> = s(<u,Au>+<v,Bv>) >= (a+b)s.

Cauchy-Schwarz and the operator norm give the claimed bound. For a+b>0 it implies injectivity of the Sylvester map (and in finite dimension surjectivity follows from equal finite dimensions, not needed here). Scalar factors A=aI, B=bI with positive a,b attain equality for any X; dropping a+b>0 does not give uniqueness. This replaces the improper exponential integral in the *native route* only; the original FPQ-1D/E analytic proof remains intact. No spectral theorem is needed for this coercivity argument.

## 2. Exact first gate scope (four draft native roots, two separate consumer roots)

[FPQPolarCore.lean](native-draft/FPQPolarCore.lean), commit 42e5c8c8a4a13f73352c61865e1d8fcea3b86722:
- FPQPolarCore.sylvester_pair_bound: explicit unit singular-pair evaluation, real quadratic lower bounds; no finite-dimensional hypothesis on this helper beyond completeness for adjoints.
- FPQPolarCore.sylvester_lower_bound: universal finite-dimensional real E (including X=0); constructs the singular pair via compact-ball maximization rather than assuming it. Coercivity as above, not just a scalar inequality.
- FPQPolarCore.orthogonal_sum_bound: for bounded real linear L,R:E->F and every v, <Lv,Rv>=0, with ||L||<=c, ||R||<=d and c,d>=0, prove ||L+R||<=sqrt(c²+d²). No finite dimension required.
- FPQPolarCore.polar_gap_constant: 16[(1/6)²+(2/13)²]<1, exact rational arithmetic over real numbers.

[FPQPolarConsumer.lean](native-draft/FPQPolarConsumer.lean), commit 2f26677fe314ed493b408cdb723e1350ede914f8:
- FPQPolarConsumer.sylvester_kernel_trivial: for a+b>0 homogeneous Sylvester equation implies X=0; explicitly invokes full coercivity root.
- FPQPolarConsumer.strict_quarter_of_components: component bounds 1/6 and 2/13 imply total operator norm strictly <1/4, invoking orthogonal bound and margin root.

No physical input, prior BFSS source import, or PaperLib import. These draft modules are outside the active Lean tree; they are not theorem-atlas entries, and their source is not asserted to elaborate. Root names and mathematical statements are the acceptance targets; repair elaboration if needed without weakening hypotheses/conclusions or silently replacing the original operator norm by the entrywise/Frobenius norm. Do not introduce a hypothetical norm-attaining pair into the FULL root.

## 3. Pinned donor source review

Baseline manifest 67d01d2717d0aaff59fb8814bb53581b961f42b4; toolchain blob ba8ebf2dbaf6a668cd2a0e086186d6d569b69ff5, Lean 4.34.1. Mathlib revision d13f23b723b8a846827a245b89c10fc7d3f11612. The following source files were fetched at that exact revision; existence and statements inspected, NOT separately kernel-checked.

| Source relative to Mathlib/ | Blob | Relevant declarations |
|---|---|---|
| Analysis/InnerProductSpace/Adjoint.lean | 2a6292b78ff0806a603bc86f966096dd67cf2dc6 | ContinuousLinearMap.adjoint (linear isometry equivalence), adjoint_inner_left/right, adjoint_comp, norm_map_iff_adjoint_comp_self |
| Analysis/InnerProductSpace/Basic.lean | 75aac879ab48e009bb05b5a71a189750e85382e9 | real_inner_le_norm, real_inner_smul_left/right, real_inner_self_eq_norm_sq, eq_of_norm_le_re_inner_eq_norm_sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero |
| Analysis/Normed/Operator/Basic.lean | 0e6112200b6435832001d46b94f1aa6f6a35d0f0 | ContinuousLinearMap.opNorm_le_of_unit_norm, opNorm_le_bound, le_opNorm, le_of_opNorm_le |
| Analysis/Normed/Module/FiniteDimension.lean | 7acfd4dbd8e38944b0e6b935086dda443187b532 | FiniteDimensional.proper, proper_real instance |
| Topology/Order/Compact.lean | 8e1982cb6cd1f808ded359ffdb0afa8ee9a8bdba | IsCompact.exists_isMaxOn |
| Topology/MetricSpace/ProperSpace.lean | 98fc4a762880408f9abf13a39b0f308e5341ce3a | compact closed ball, compact sphere |
| Analysis/InnerProductSpace/Spectrum.lean | 37ec781f5e915ce7189ea04fe4c36f852ea91c24 | symmetric eigenvectorBasis, apply_eigenvectorBasis (later adapter only) |
| Analysis/InnerProductSpace/Positive.lean | dfeea1d22145aa5e14fe4588b9aa41a4451e4753 | ContinuousLinearMap.IsPositive, isPositive_adjoint_comp_self (later adapter only) |

The draft explicitly imports Adjoint, FiniteDimension, Topology.Order.Compact, and Linarith/Ring/NormNum tactics; no blanket Mathlib import. Source pin verification does not prove every expression elaborates under the pinned toolchain. Check namespaces, instances, coercions, linter behavior and tactic goals on native replay. Do not upgrade the toolchain. FPQ-0A external PaperLib axiom receipts remain outstanding independently.

## 4. Bounded exact non-vacuity and negative evidence

[fpq1f_sylvester_pair_replay.mjs](fpq1f_sylvester_pair_replay.mjs), commit ee6dcb3a8421c2ef71d2ddd626da150f7b2fc3ee. Executed same function before writing: 8 positive exact BigInt assertions and 2 negative controls. Noncommuting symmetric A,B have coercivity lower bounds by diagonal dominance, and X=UV^T for U=(3,4,0), V=(0,5,12) has norm 65 by rank-one formula. u=U/5, v=V/13 give an explicit rational singular pair. Exact pairing is 35177/65, exceeding (a+b)||X||=130. Scalar factors 2I and 3I attain equality. A=B=0 and A=I,B=-I both give nonzero homogeneous kernels. These are algebraic controls, not native execution or a proof of the general theorem. Prior FPQ-1E noncommuting rectangular and rank-loss controls stay linked.

## 5. Qualification preflight and test contract

Separate reviewed execution decision required per [AGENTS](../../AGENTS.md) and [scoped release](../maintenance/MAINTENANCE_EXIT_NETWORK_REVIEW_2026_12_05.md). Candidate-only isolated worktree at recorded branch commit, no main edits; verify toolchain string, complete manifest identity and dependency checkout revisions before compile. Preserve preflight, exact source blobs, command, stdout/stderr, elapsed time and exit code. Neither lean nor lake is installed in the current execution environment; no actual build attempt or simulated GREEN.

Proposed native replay from pinned repository lean/ directory, after approved pinned dependencies are provisioned: copy both draft files into a temporary isolated module root (not the canonical source tree); use lake env from the existing pinned project, set LEAN_PATH to include temporary module root, compile FPQPolarCore.lean with output FPQPolarCore.olean, then compile FPQPolarConsumer.lean importing that olean in a separate process. Use warnings-as-errors (option in both drafts and explicit -DwarningAsError=true if needed). Confirm actual elaboration of four roots plus two consumers. Retain all six exact #print axioms reports, allow only propext, Classical.choice, Quot.sound; subsets are allowed, not necessarily all three. Fail closed on missing roots/reports, sorryAx, any project or custom axiom, skipped consumer, altered source pins or warnings. A source token scan is supplementary only. Re-run exact positive/negative controls. Gate execution should use only read-only repository permission, pinned dependencies and manual dispatch if local provision is unavailable; no workflow has been created or enabled. Any RED is evidence; fix the exact failure before retry, not weaken the statement. Do not merge or add to canonical theorem atlas based on this contract.

## 6. Remaining adapter obligations and order

After the small gate, separately construct the full rectangular factorization result: J,Q:E->F isometries (J*J=Q*Q=I), A,B:E->E self-adjoint with lower bounds a,b>0, N=QB, M=JA, Eerr=N-M, C=J*Q. Derive algebraically A(C-I)+(C-I)B=J*Eerr-Eerr*Q and (I-JJ*)QB=(I-JJ*)Eerr. Use operator norm bounds, surjectivity/coercive inverse of B, and pointwise orthogonality between J(C-I) and (I-JJ*)Q to obtain FPQ-1E's estimate. Factor existence for actual N requires B=(N*N)^(1/2) and invertibility from ||N-JA||<=delta<a, with b>=a-delta; handle this as its own adapter. Do not assume final polar estimate, positivity of arbitrary noisy matrices, or commutation of A,B. Use the generic finite-dimensional lemma only after native receipts. Next consumer: transfer normalized HS norm to matrix spectral norm (factor 4 at dimension 16), show lower gap via triangle inequality for Gamma(n) and perturbation, then separate continuity/eigenbundle isomorphism. The geometry and ART transfer remain analytically inherited (no new qualification). Preserve all four Hopf cases and no claim of exact finite-R Clifford algebra or normalizable BFSS zero mode.

Network: FPQ-1D/E -> FPQ-1F (method refinement); exact original Gamma9 FPQ-1C -> later spin gap consumer (prospective); ART v0.3 -> readout premise only; FPQ-0A remains independent external audit; canonical physical existence priority unchanged. Index on scoped branch, not canonical network graph before review. Stop at candidate-contract checkpoint; only proceed to native activation after reviewed execution contract.
