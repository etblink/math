# RD0 R1 — reviewed bounded candidate contract (2026-11-28)

Project Lead authorization; canonical main baseline 264aea7efca8170a73466e4cb40de17b077b855d. The owner clarified that absence of local Lean/Lake is longstanding and is not a reason to defer incremental qualification. Use the established remote strict-CI method. This contract releases only RD0 R1 for staging and manual dispatch, not any other workflow or source gate.

## Claim
For a densely defined self-adjoint complex Hilbert partial operator H, a unit psi and c>=0, suppose every u in the actual H.domain satisfies ||inner psi (H u)||² <= c ||H u||². Produce k : H.domain with H k = 0 and 1-c <= ||k||². Independent consumer specializes c<1 to nonzero k. No assumption of closed range, bounded H, spectral gap or nonnegative H. No source BFSS existence promotion. Proof: closure(range H.toFun), closedness of the pairing bound, orthogonal decomposition, adjoint domain definition for the orthogonal component, self-adjoint graph transfer, Pythagoras. See local-exact/RANGE_DUALITY_FIDELITY_AUDIT_2026_11_28.md. The endpoint controls in that note were actually replayed locally in Python Fraction during this review (q=16/25, norm z²=256/25, reciprocal-column norm²=16, squared pairing=4096/25, F=9/25; wrong factor, nonfixed and wrong-square controls rejected). The infinite-dimensional nonclosed-range control remains analytical.

## Static donor review
Exact Mathlib commit d13f23b723b8a846827a245b89c10fc7d3f11612, Lean v4.34.1; inspected pinned API:
- Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean aadf27fbbe3a61b72addc0bb0bed5e7fb8c2b1e6: exists_add_mem_mem_orthogonal; completeSpace projection.
- Mathlib/Analysis/InnerProductSpace/Orthogonal.lean 0f349bcd1adcfc5fd6bc344ad81dcf7d62b55541: mem_orthogonal and mem_orthogonal'.
- Mathlib/Analysis/InnerProductSpace/LinearPMap.lean d23a4b7eb98846403de0228106bbaeb022b85a21: mem_adjoint_domain_of_exists, adjoint_apply_eq, isSelfAdjoint_def.
- Mathlib/LinearAlgebra/LinearPMap.lean e8141c16f5dd94b7fa7e010c9b0487c5b40cecc8: toFun, mem_graph, mem_graph_iff.
- Mathlib/Topology/Algebra/Module/Basic.lean 5097dd7ae0d4e5c2eb3f8cb96adeb5bb188b83cd: topologicalClosure, completeSpace.
- Mathlib/Analysis/InnerProductSpace/Basic.lean 75aac879ab48e009bb05b5a71a189750e85382e9: inner_self_eq_norm_sq_to_K and norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero.
- Mathlib/Analysis/InnerProductSpace/Continuous.lean 9a1da37f54de0e26c844c4feaed411470d5b2c7f: Continuous.inner.
- Historical CI donor at cab6a648457fbedfbb2451fd4b148323ec5a08ec:archive/ci-workflows/2026-11-28/bfss-csqf2-original-common-square-strict.yml, blob 335baf125078bad15b61b80cf533b9b1982b79a2. Reuse pinned checkout/artifact actions and axiom whitelist, not historical executable path or 137 BFSS pins: RD0 has no source-specific import.

## Candidate and acceptance
Stage only BFSSRD0RangeDuality.lean and BFSSRD0RangeDualityIndependentAudit.lean; source import Mathlib partial operators/projection/continuity and tactics only; independent consumer imports the source. Explicit no autoImplicit, warningAsError, no sorry/admit/axiom/unsafe/native_decide; source theorem kernel_member_of_range_pairing and consumer nonzeroKernelFromStrictRangeBound both require exact axiom reports, allowed only propext, Classical.choice, Quot.sound. Verify exact source/consumer blob pins after staging; workflow manual dispatch on main with required approved full SHA equal to event SHA and checkout HEAD, permissions contents read, actions pinned, toolchain and Mathlib exact, verify frozen dependency blobs and native source plus consumer, preserve logs with always upload. No push/schedule triggers. No local compilation claim or qualification until original CI receipt inspection. The current candidate is prospective; if RED, retain first causal diagnostic and make bounded repair. Current physical status unchanged. RD1, G16, Hardy and finite-to-analytical source binding remain distinct.
