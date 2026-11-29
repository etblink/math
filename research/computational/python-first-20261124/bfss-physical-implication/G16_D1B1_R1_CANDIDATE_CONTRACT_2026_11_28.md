# G16 D1B1 R1 — original ordered gamma-word adapter

2026-11-28 Pacific. Baseline c1c78dbee1c1c48f12c3e6a5d630dfb03d27119f. RD0/RD1A/RD1B strict. This reviewed candidate releases only G16 D1B1 R1 for bounded native staging and exact manual dispatch. Reuse the November 28 retrospective inventory, no repeated Gram or incidence computation.

## Scope

For each existing TripleLabel x=(t,k) use the literal planeLeft/planeRight and tripleSupport. Prove the sorted list equals [k,i,j] if k<i, otherwise [i,j,k]. The finite statement uses kernel decide (no native_decide), on precisely the 28 admissible labels. Use D1B0 thirdAxis_outside and the original gamma anticommutation theorem for two swaps in the latter case; both branches give the positive canonical word, not an equality up to sign. Source theorem for arbitrary original AlgebraData 2 M. Reuse GammaIdentity.word_singleton and bind the literal G2 originalHardyY coefficient at every t,X,A to the same singleton and triple words with unchanged 1/16,1/56 and sign. Independent consumer specializes literal ordered word and Y binding to pairedAlgebraData. No changes to originalHardyY or gamma, no new counting, no Frobenius Parseval or G15 numerical join in this gate. Next G16 D1B2 generic Frobenius finite-sum refolding and incidence weight join; then G15 half-CAR conversion. No claim of full Hardy or existence.

## Exact source donors

- D0 a4e71f5d41e505a93e4e7cb70494d4c0a8e774cd, strict diagnostic #43768003845.
- D1B0 c5d12678d7916db42c8c8e009118c57e609002d5, strict diagnostic #43773462950.
- D1A 3956f0a3f62164a0ae1245beb0c0f07e034e60cb, strict diagnostic #43769722679 (future Frobenius refolding, no duplicate proof).
- G2 952890f8056c2b115d69a03c08c39762210c1a0b originalHardyY; G15 1a6765a57f4dcea2a1d7f05ac5d37dbbade9bdfc originalHardyTau_fourPlane_sum_norm_sq.
- GammaWords d12051e70de679f5458dbd456667a32c7b407ce4 word/gamma_anti; GammaIdentity 45e58da900a7691b88e5760a483b8adff1c7f015 word_singleton; Core 9882359ced78b0a3bd7e2f057974bd0a031b3e60.
- Retrospective inventory 1c90a3acfe5f166275b4c16d3bfc78012d5d7f4f; analytical compact-flow audit as previously pinned. Independent paired consumer uses existing pairedAlgebraData binding via CSQF1 transitive import.
- Reuse accepted RD1B workflow template and exact toolchain / manifest / Mathlib pins; no old workflow modification.

## Acceptance

New source P3AuxHardyG16OrderedWordAdapter.lean with roots tripleSupport_sort_literal, originalGamma_ordered_triple_word, originalHardyY_plane_word_expansion; new independent consumer P3AuxHardyG16OrderedWordIndependentAudit.lean with pairedOrderedTripleAudit, pairedHardyYWordAudit. Exact imports, five axiom reports, allowed only propext Classical.choice Quot.sound, strict warningAsError and autoImplicit false, no sorry/admit/axiom/unsafe/native_decide. Manual-only exact main SHA dispatch, pin candidate source, consumer, donor blobs, contract and accepted workflow, environment; original CI artifact always retained. Native compilation unavailable locally, STAGED_UNTESTED until reviewed strict CI. Physical classification AUDITED_COMPUTER_ASSISTED_ARGUMENT unchanged.
