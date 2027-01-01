# Fixed52 source-first independent review — Lead disposition

Date: 2027-01-01. Status: **L, unchanged; CONDITIONAL PASS (incomplete independent build and kernel check).**

Candidate: `7cf3253a14cd603bec4996f34c0440f970d4ff2c`, tree `4e0d9ae6e6b54ef5f88c9d1b2cd9ee49452e21e0`. Root: `FCP.Fixed52End.fixed52_nonzero_kernel`.

The reviewer independently regenerated the source closure and reports 913 of 7,328 project modules compiled and checked. This does not yet reproduce the root. The author built all 7,328 but checked 2,688. These are separate populations and must not be added together. The reviewer reports an independently compiled primitive-definition equivalence for the root proposition, exact confirmation of the numerical margin conditional on its seven identity families, and an exact seed invariance check. The seven families and final composition remain to be independently replayed.

## Lead evidence reconciliation

The supplied report and receipt match those inside the unchanged evidence archive. The Lead's small independent table/log verifier reconciles the 7,328 recorded source hashes, 10,744 base object hashes, all 913 paired build/check log records and their object hashes, 266 archive-hash comparisons, warning exceptions, and remaining counts with the pinned author's `data/closure.tsv`, `data/measured.tsv` and `RECEIPT.json` in `research/fixed52-source-first-20261231/`. Its output is `lead_evidence_audit.json`. This is a consistency audit of reported evidence; the Lead did not recompile or kernel-check the project.

The reviewer's synthetic negative control reports that a build and axiom report alone can miss an invalid proof. Full independent leanchecker coverage is mandatory. There is no reported evidence that the candidate uses such a bypass. Do not weaken the checker requirement.

The Lead's current workspace has about 9.7 GiB total RAM and only 2.9 GB free storage, below the replay's observed resource demand. Continue the existing independent run rather than starting over on this machine. A genuinely better independent machine may be considered if one becomes available; preserve provenance and verify checkpoint data, never substitute author/BU objects for reviewer-built objects.

## Authorization to the independent reviewer

Continue the replay on your existing machine from the verified checkpoint, in bounded segments of approximately 110 minutes, without seeking routine permission between segments.

1. Preserve the current reviewer-built object directory and replay ledger. The supplied evidence tar contains tables, scripts and logs but no compiled objects. Retain the actual checkpoint on durable storage where feasible within your environment; do not put the bulk objects in the source repository.
2. Keep the candidate checkout clean and pinned, the base pins and digests unchanged, and the same source-only policy (no author/BU/CI project objects, no --unpack or --learn). Reuse only your verified reviewer-built checkpoint objects, with source/toolchain/import/object validation. Preserve the two documented warning exceptions, no new exceptions.
3. Build and run leanchecker on the remaining 6,415 modules (4,648 Fixed52Generated and 1,767 others), including Fixed52End, so the final ledger records 7,328 distinct build and successful checker entries. Preserve machine-readable per-module evidence and any negative outcome. Stop on actual integrity or proof failure and report it; ordinary bounded interruptions may resume.
4. Compare the actual root declaration with the literal expected statement in the pinned author's RECEIPT.json, allowing formatting differences only, and confirm its complete transitive axiom set is exactly Classical.choice, Quot.sound, propext. Check the full project-object digest against 2540a98b1ae165ad97c503d66ea80458fced250c1853a62138445a6d9261abde and the full source and base digests against the pinned receipt. Preserve the final root statement, axiom output, per-module ledger and machine-readable final receipt.
5. Report regular concise checkpoints and any material blocker; the estimated 35 hours is not a deadline. Keep the final status LOCAL_SOURCE_FIRST_NOT_QUALIFIED pending Lead disposition. Do not trigger a qualification workflow or edit main.

The generator count discrepancy is documented: 6,115 emitted, 6,107 in the root closure. It is harmless for this replay; no need to modify the candidate.

Original AX/BA/BB generated-source custody is separately preserved on the parent custody commit `f15bcc39c266e36553b8c9d9607df7f65e6ab6d5`. This review record does not change that custody or the mathematical candidate. Uniqueness research remains separate and its qualification status is unchanged.
