# BMN finite rotation algebra R1 — proposed qualification contract

January 2, 2027. For review before native staging. Local rehearsal only.
Baseline main bed5241a907eb1404a3307a7962ff08e59389b33.
No active candidate, workflow, dispatch or change of qualification policy.

## Claim and exclusions

For any unital associative real algebra A, set
U(L,t) = ordered product over K in L of cos(t/4) 1 + sin(t/4) K.
The exact proposed acceptance statements are the five named theorems
in Consumer.lean.txt, with their binders unchanged.

* addition assumes pairwise commuting K with K² = -1 and proves the real parameter group law.
* turn and twice have no commutation or square hypotheses. The values
at 2π and 4π are the ordered product and (-1)^length respectively.
* unitary adds a star ring, real star module and star K = -K. It asserts both inverse identities.
* sign assumes K² = -1 and Ka = -aK. Conjugation by the factor
at t and its opposite time gives cos(t/2)a + sin(t/2)Ka.

ZMI1 (run 51480186595) addresses invariance of zero modes under the
paired group. This proposal targets the explicit finite factor algebra
used in the BMN spin action. It neither requalifies ZMI1 nor certifies
a group representation on the physical domain. It does not cover gamma
orientation, parity, paperJ, energy covariance, FIXED52, existence or
uniqueness. The 18 source reports are dependency checks. The requested
scope is the five consumer claims.

## Frozen sources and local replay

Original source commit a0a919348081aa69106071347f4e0546fd62e15d,
research/zero-modes-20261223/bmn-finite-spin-20270101/lean/.
RotCore.lean daefdcd350809b7c7b4a8e6a9b4e85942ec5a5e9
CARPlane.lean 0f24e24eb9cd346727da08073b31c9b86e777daa
Consumer.lean 450940dfb008947b7f17b9188e031c7ec9062698
Both donor files match research head 58978983a510886b870d1d783958353de324f173.
RotCore imports Mathlib only. CARPlane imports RotCore. The separate
consumer imports CARPlane and writes the factor product explicitly.
It checks interface and sign, with the same proof chain and Lean kernel.

To reproduce locally, copy the two pinned files and the three scripts
into an empty directory. Copy Consumer.lean.txt there as Consumer.lean.
Run bash check.sh MATHLIB LEAN_BIN, then bash controls.sh MATHLIB LEAN_BIN,
then python3 audit.py. Use Lean 4.34.1 and the Mathlib commit in local.json.
The three builds and checker processes exited zero here. The Mathlib cache
was prebuilt. Both deliberately false consumer mutations failed with the
expected type mismatch. Their failed elaboration reports are excluded.
The audit parses exact names, report counts and allowed axioms. Checker exit
codes are enforced by the shell. The logs alone cannot prove those exits.

## Review and stop conditions

Follow AGENTS.md and the December 19 Project Lead operating procedure.
Before staging, review these statements and donor and consumer pins,
reconcile the RSKA reuse and negative records in a checkout with its
snapshot objects, and confirm the proposed scope. This workspace used
direct records and lacks the snapshot checkout. No RSKA run is claimed.
Use the dispatch-only ZMI1 workflow as the reference for a separate
main candidate. Keep contents and actions read-only, use pinned actions,
no stored checkout credentials, exact candidate_sha equal to GITHUB_SHA
on refs/heads/main, and verify all source, consumer and harness blobs
before execution. Keep the project module path empty except these sources
and fresh outputs. No prior project closure is required. Require strict
warnings, the three checker exits, all 23 exact reports and both negative
controls. Stop on any mismatch, missing report, unexpected success,
unexpected error or missing evidence. Preserve logs and the first cause.
After separate dispatch review, require a manual run, receipt and closure
artifacts with verified identity, size, digest and expiry, then issue the
scoped decision and update the roadmap and catalogue if accepted.

## Precedents checked

At 3f38e7d79ef7e49f5c8a5dcf37276d7b4d1e77bd the archived workflows
bfss-m4-w0b0-r2-complex-scalar-commutant-strict.yml and
bfss-ugc0-full-core-gauge-covariance-strict.yml include Lean consumer
checks. The SEC1 receipt records an extra statement reading before
dispatch. Existing case-specific conditions remain in force. No
universal second-AI replay rule is inferred from these examples.
