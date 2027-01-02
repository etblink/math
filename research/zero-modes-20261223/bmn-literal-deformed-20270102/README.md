# Literal original deformed charge and closed graph binding

Parent 9e90351d32ebe4bb25046f61f6768f829803e6d7. Native donor pin
37a740297b4384a8d01ec8803aec9baa5f005786. Lean 4.34.1, Mathlib
d13f23b723b8a846827a245b89c10fc7d3f11612; no imported project objects
other than those actually built on the earlier local research chain and
the ongoing source replay. DeformedCharge and the G4K9D source
massless-identity donor compiled strictly and passed stock leanchecker
before LiteralFullBinding (see the receipt).

LiteralDeformed proves, for arbitrary N and h,m, that the literal
deformedCoreCharge h m differs from deformedCoreCharge h 0 by
m times nativeOrdered. The matrix splitting uses exactly
PotentialBasis.bracketMassMatrix, and the multiplier split preserves
the original spin/charge index orientation. LiteralFullBinding consumes
the existing sourceUnconditionalCoreCharge_equal declaration and proves
without further hypotheses

    M.deformedCoreCharge 1 m a f = nativeCharge M m a f.

This binds the previously formalized native deformed charge to the
actual upstream source at h=1 for all real m. It proves the symmetry
pairing and identifies both the core graph and its closure with the
range and closed range of the literal upstream family. The result
does not identify h≠1 with a scaled copy of nativeCharge. The actual
literal mass normalization is m as defined by upstream; no independent
equivalence to a paper parameter or to a selected three-charge square
is asserted here.

Both modules compiled strictly (lean -j 1 -DwarningAsError=true) and
passed leanchecker. Eight printed theorem roots, three standard axioms.
Failed drafts are retained. Build after NativeClosedGraph, DeformedCharge,
and the pinned G4K9D dependency cone:
    lean -j 1 -DwarningAsError=true -o LiteralDeformed.olean LiteralDeformed.lean
    leanchecker -v LiteralDeformed
    lean -j 1 -DwarningAsError=true -o LiteralFullBinding.olean LiteralFullBinding.lean
    leanchecker -v LiteralFullBinding

## Gauge domain reuse

At the same native donor pin, CovariantFields.deformedPotentialMultiplier_covariant
already proves the potential gauge covariance at arbitrary h,m.
UGC0.related_kinetic is independent of h,m. NativeGaugeConsumer.lean.txt
generalizes the original UGC0/UGC1 and D3B proof patterns by substituting
the literal deformed family. It is an uncompiled candidate. The exact
84-module union of the UGC1 and UGC4 cones has 19 modules in the prior
native replay manifest and 65 additional modules. All 65 additional
source blobs were fetched and hash-verified in this workspace.
gauge-extra-closure.json records those exact source pins and imports.
No new source replacements or qualification changes.

native_resume_extended.py is an unexecuted extension of the already
running native_resume.py, taking the root name fragment as its first
argument and merging the extra closure into ../checkpoint/closure.json.
It is intended to run after the current replay ends, reusing verified
object-hash receipts. E.g. select G18HBD21PairedClosedGraphPullback,
then BFSSUGC1FullCoreGaugeAction, then BFSSUGC4PhysicalGraphCoreIdentification.
The extra sources exist locally; retrieve them from the pinned Git
commit using the manifest if workspace is lost. Never run two replay
processes against the same receipt file concurrently.

The physical domain still needs rotation-gauge commutation and actual
Haar graph compatibility. The original G18HBD19 replay is in progress;
the included receipt is a snapshot. Status L. No uniqueness claim.
