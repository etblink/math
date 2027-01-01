# Independent review request — FIXED52 source-first existence proof

Repository: etblink/math

Pinned recovery candidate: 7cf3253a14cd603bec4996f34c0440f970d4ff2c
Directory: research/fixed52-source-first-20261231/

You are the independent reviewer. Assess whether
`FCP.Fixed52End.fixed52_nonzero_kernel` is reproducible entirely from
source and whether its exact conclusion is the intended nonzero kernel
of the normalized physical paired SU(2) BFSS Hamiltonian.

1. Use a fresh machine or isolated clean checkout at that commit.
   Read SOURCE_RECOVERY_2026_12_31.md, REPLAY_RECIPE.md, RECEIPT.json,
   the recovery scripts, recovered assemblies and the literal final
   theorem. Freeze the toolchain, Mathlib revision and all pinned
   package revisions; record their identities. Start with an empty
   replay directory, with no project .olean from the author, BU
   archive or previous CI. A trusted pinned Mathlib cache is permitted.
2. Regenerate the 6,107 sources using the historical generators and
   replay recipe. Do not use --unpack or --learn. Ensure all 7,328
   project sources match the published closure. Verify no archived
   project objects enter the search path. Inspect the script's resume
   checks, warning exceptions and assertion/exit handling; use
   checkpoints if required, but maintain immutable base custody.
3. Compile all 7,328 modules; run leanchecker on all 7,328, including
   all 4,864 Fixed52Generated family modules. Confirm the exact root
   statement, complete transitive axiom tuple, and no sorryAx or
   unapproved computational trust. Report actual source/object
   digests and differences against the published receipt, including
   the two explicit deprecated-name warning exceptions. Byte
   differences across toolchains or environments require explanation.
   The expected status is LOCAL_SOURCE_FIRST_NOT_QUALIFIED.
4. Independently inspect the important proof interfaces: the literal
   seed and trial form/mass binding, the assembled contraction and
   inequality certificates, the endpoint kernel implication, and
   the exact physical Hilbert space/Hamiltonian/domain identification.
   Separate acceptance of the compilation/replay from semantic
   acceptance of the intended theorem. Report any unsupported
   hypotheses or changed definitions. A same-kernel checker is not
   a second independent theorem prover; no second kernel is required
   for this review.
5. Return PASS, CONDITIONAL PASS or FAIL with pinned evidence,
   exact remaining obligations, measured timing and resource use,
   full receipt, and reproduction commands. Preserve negative
   findings, incomplete checks and failed attempts. Do not modify
   the candidate or main, dispatch qualification, or infer
   uniqueness. The existing local existence status stays L until
   the Lead reviews the evidence and an authorized qualification
   is completed.

The Lead has separately recovered AX, BA and BB original source
artifacts. All 1,201 generated colour-template, colour-partition
and exchange modules in scope match the original source bytes.
That comparison is useful provenance evidence but does not replace
your independent replay.
