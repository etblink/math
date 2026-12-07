# FPQ consolidation boundary — concrete Gamma9 spectral stability

Owner requested a proper boundary for eventual consolidation into canonical main after run 47775113549. Initial comparison: branch 142 commits ahead, zero behind, 108 changed files confined to FPQ research and branch workflow launchers; merge base 209fbeb4930fd06426a9a1d3fec2af142042e7f0. The 63-root FPQ-1S R2 receipt is independently verified. See [qualification](FPQ1S_R2_GREEN_QUALIFICATION_2026_12_06.md).

## Proposed mathematical release boundary

FPQ-1T is the final concrete consumer for the first release. From the exact-source Gamma9 frame J, input N with symmetric realized matrices, symmetric coercive A and ||N-JA||<=delta<=m/7, construct a single positive Gram factor B and polar isometry Q. Prove Q preserves the symmetric matrix carrier by surjectivity of B (not an extra premise), and for all unit u and all t in [0,1] the realized interpolation H(u,t) is self-adjoint with ||H(u,t)v|| >= (1-4||Q-J||)||v||, a strictly positive constant uniform in u,t. Real eigenvalues have absolute value at least that constant. The independent consumer must qualify in strict pinned replay, with 63 donors and six new roots. FPQ-1M establishes uniqueness separately.

This is a self-contained conditional finite-dimensional spectral-stability result, not a proof of Hopf bundle persistence or BFSS ground-state existence. Spectral projection continuity, rank-eight bundle homotopy/identification, physical readout transfer and native canonical BFSS import remain separate. No external dependency or megatheorem adoption. The original Gamma9 extraction is source-equivalent, not a native import.

## Merge readiness and housekeeping

1. Obtain GREEN_QUALIFIED for FPQ-1T (or narrow repair), audit exact commit, archive hash, all root reports and crosswalk flags. Preserve raw receipt, diagnostics and RED history with immutable provenance; do not treat 30-day artifacts as permanent archives.
2. Recompare canonical main and branch. Review scope, dependency pins and all changes. Archive historical branch-only launchers by exact immutable commit/path/blob in the existing CI provenance catalogue; avoid reactivating 23 historical FPQ workflows on main. Keep proof source and reproducible runner paths and test the archive mapping. Preserve branch ancestry, not a squash that loses negative knowledge.
3. Connect FPQ to research/README.md, root README, BFSS_ACTIVE_ROADMAP.md and the RSKA/knowledge atlas using explicit typed dependencies and limits. Distinguish standalone Mathlib qualifications from canonical BFSS gate status. Review actual current main frontier before merge; do not reset any main research priority.
4. Use a reviewed consolidation commit and normal two-parent merge after owner authorizes the merge boundary. Keep branch as immutable evidence ref; subsequent work can proceed in canonical main under the scoped-release rules. No upstream merge.

FPQ-1T is an explicit stopping point; do not defer consolidation indefinitely to the full conjecture. If a difficult FPQ-1T obstruction emerges, FPQ-1S is an already-qualified fallback archive boundary but lacks the integrated concrete gap theorem. Main unchanged.
