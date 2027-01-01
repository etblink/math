# BMN direct square energy, physical-domain dilation, and evidence reuse

2027-01-01. Parent d4440630291770c27adc6af1c35df57db081a1f4.
Status L for 17 new independently kernel-checked declarations; the literal
paired model binders are not compiled here. Physical R1 and uniqueness remain
unqualified. No model, existing theorem, main or existence replay modified.

## 1. A smaller proof interface, not a smaller full mathematical cone

Use the existing original-source G0 theorem
FCP.BFSSCSQG0Literal.physicalSquareDifference at the same fixed input on
pairedGaugeData.invariantCore. It gives the pointwise difference of
Q_w(1)^2 and Q_z(1)^2 equal to zero for equal real spinor norms. The
direct weightedSquarePoint theorem is a two-module extension of that
donor and is unnecessary. No separate mixed-anticommutator theorem or
premise concerning charge outputs is required.

DirectSourceEnergy proves, using the existing coreSymmetric_real_smul
and coreSymmetric_sum lemmas, symmetry of the literal weighted source
operator for all real spinors. The pointwise square difference on f
implies equality of the squares as smooth-core vectors and therefore
of their L² energies by symmetry. Select each coordinate spinor in turn
to get, for unit w,

    ||coreToL2(Q_w(1) f)||² = M.coreForm f,

conditional only on the stated pointwise square differences at that
input. Uses the existing L6G3 and Core sources, not the concrete G0
proof. The thin PairedDirectSourceEnergy draft passes the existing
literal G0 theorem to the checked direct consumer.

## 2. Reuse of already independent source-first evidence

From the previous 230-module source-pinned closure, exact dependency
subsets have the following coverage:

    cone             project count     independent build + checker
    GaugeCore                   24                           24
    physicalSquareDifference   223                          223
    weightedSquarePoint        225                          225
    previous paired route      230                          229

The lone missing module is MixedAnticommutators. All 223 direct-cone
modules have strict policy S, zero warnings, exact source hashes and
object SHA-256 matches to the author, with successful independent build
and checker records for the same object/key. The data are from the
reviewer's previously supplied evidence for author candidate
7cf3253a14cd603bec4996f34c0440f970d4ff2c, not a new replay by the Lead.
This is an audited subset of a CONDITIONAL PASS overall existence review;
it does not elevate the root existence theorem. The exact reviewed
Gauss-square object digest is
af23aff4484dfc85f2bc4b7b352315a6c496395300215c0c413f2b41bf735f40.

Reproduction: use previous bmn-dilation-source-20270101/paired/{closure.json,
measured.tsv}, and modules.tsv/replay_log.jsonl from the previously preserved
fixed52_review_evidence.tar.gz (sha256
2412595381be2e8ae58b6c61c32f52f29c1b6dc932de15c9d70ecff9819e7339).
Run evidence/audit_overlap.py with those four paths; compare stdout to
evidence/coverage.tsv. Run evidence/negative_controls.py with the same
arguments; three altered-input controls must be rejected. The verifier
matches source and author/reviewer object hashes, policy, warning count,
build/check ledger keys, membership and all counts. It does not verify
the kernel again or replace the reviewed objects. The full prior evidence
already received an independent table/log consistency audit.

A brief new local GaugeCore cone replay using the author's exact compiler
flags also built GammaWords and Core with byte-identical SHA-256 to the
author; the remaining jobs were stopped. Compared to the earlier run
under different compiler flags, this supplies evidence for the compiler
configuration explanation of the mismatch for these two modules, not a
full diagnosis for all modules. No new checker was run for these two
exact-flag objects. Their prior independent checker receipts do match.
See logs/gauge-run.log and gauge-ledger.jsonl.

## 3. Checked dilation and the physical input domain

DilationDomainTransport proves the literal pointwise-to-Hilbert
equivariance equivalence for any pair of spatial real and fiber complex
linear isometries, including the reverse direction. The proof uses the
actual Lp pullback and compLp maps, equality almost everywhere, and
continuity of smooth inputs. It also formally quantifies over every
positive coupling h using a positive cube root, with the exact massive
linear-field transport for arbitrary coefficients.

ScaledSourceEnergy proves both directions of dilation equivariance,
and uses the earlier literal homogeneous charge transport and
surjectivity to prove the common energy for every h>0, provided the
input predicate is dilation-invariant in both directions and the
h=1 common energy holds. The comparison is to the average of the actual
sixteen scaled coordinate charges, not an abstract energy.

FixedSpaceDilation proves that the intersection of kernels of these
literal Hilbert pullback-minus-fiber-action maps, and its comap under
coreToL2, are dilation-invariant in both directions. This is the exact
formula of GaugeData.physicalSpace and invariantCore. The thin actual
GaugeDilationBinding draft specializes this theorem; PairedScaledEnergy
then composes it and the direct G0 consumer for the paired model.
The three drafts are not counted as compiled declarations.

## 4. Verification

Four modules: DirectSourceEnergy (6), DilationDomainTransport (4),
ScaledSourceEnergy (5), FixedSpaceDilation (2). All compiled with
warnings as errors and autoImplicit false; all printed declarations
have only propext, Classical.choice, Quot.sound; all four passed
stock leanchecker. Development used the earlier checked Core/L6G3/
dilation objects and pinned Mathlib/toolchain objects. No independent
whole-chain fresh-directory run in this session. Logs in logs/.
Replay the new generic modules after the previous pinned replay:

    bash replay.sh REPO MATHLIB LEAN_BIN NEW_OUTPUT_DIR

Actual concrete binder recipe, on the existing reviewer's machine or
using their independently checked source-built object checkpoint
provided with verified read-only custody, AFTER the separate existence
work can safely accommodate it:

    bash reviewer_bind.sh REPO MATHLIB LEAN_BIN REVIEWER_OBJ BASE_OBJECTS_TSV NEW_WORK

The recipe stages ONLY the exact 223 previously checked project
objects with source-first reviewer custody, verifies their expected
SHA-256s and all 10744 base objects from the earlier reviewer receipt,
checks source file hashes and compiles the required consumer modules
from source with the same objects (no mixing of locally differently
compiled Core objects). Check the three actual binders and axiom
outputs. Do not obtain or substitute author/BU objects. The script
has been syntax-checked but not executed: the review receipt archive
does not contain compiled objects, and those are not currently
available on this machine. Do not interrupt the independent existence
replay to execute it. The reviewed coverage avoids duplicating the
whole 223-module computation when the existing verified checkpoint
is available.

## 5. Next work

Finalize literal binders with an existing checked object checkpoint,
then identify the three BMN mass/kinetic/potential operators with
these exact weighted operators and invoke the previous form bridge.
In parallel research (not parallel replay resource contention),
continue the finite rotation action, central parity, fixed-circle to
angular generator action, input Fourier completeness and graph-domain
closure. Do not infer a positive massless gap from the massive gap.
R2/R3/R4 and both existence/uniqueness qualifications remain unchanged.
