# BMN finite rotation algebra R1 — scope and reuse review

Reviewed the proposed contract at 35fd362722e432fccc0cf2e1a8f47e046760591e.
The five acceptance statements are appropriate for a standalone algebra
gate. This is a Project Lead review. No independent human or AI review
is claimed. Hold native staging pending checkout reconciliation.

The source and consumer have no project imports beyond RotCore and
CARPlane. The consumer spells out the ordered product, tests its group
law, both turns and unitarity, and fixes the factor conjugation order.
The two mutations test the orientation and turn sign. The local audit
reproduced local.json from the accepted logs. For staging, check all
three source pins before compiling anything, including the consumer
whose local pin check currently occurs after compilation. Validate the
workflow and harness blobs separately, and preserve exit codes as well
as output. Keep the original manual main-only approval boundary.

The closest earlier results concern an exponential on the paired
representation. G18G constructs planeUnitary by exp(t planeK).
G18HBD2 and G18HBD4 transport Majoranas and theta. G18HBD19 gives
pairedCharge_covariance for i unequal to 8. G18HBD21 uses the inverse
action with the transposed spin coefficient on the closed joint graph.
These receipts do not assert the arbitrary-list statements in R1.
G18H R4 is RED_BLOCKED. Its source remains present and unchanged.
Do not use its presence as proof. The two failed G18HBD21 attempts
concerned continuity. Reuse the accepted R3 path for that issue.

For BMN, compare the product on plane (7,8) with the exponential,
including angle, direction, normalization and pullback orientation.
Equality of theta conjugation alone does not determine a scalar phase.
Other planes, the mass term and physical energy need explicit links.
The five claims here do not discharge those links.

## Evidence and limits

The GitHub connector supplied the four legacy graph inputs at their
pinned baseline, checked against the configured blob IDs. The network
and merge functions from network.mjs were run locally on these and
the three configuration layers. routes.txt columns are ID, route size,
RED history count, related edge count, and presence of PE-G18H.
These are metadata queries only. records.json identifies the six
primary source files and evidence paths. Each source matched its
tested commit and each primary evidence blob matched the graph.
No CI jobs or archived native builds were rerun.

Git transport failed TLS verification. Local checkouts lacked the
required snapshot objects. The full network check, receipt validation
and current tree drift check remain pending. No security checks were
disabled. reconcile.sh is syntax checked only. Run it from a clean
checkout with the original three snapshots and donor commit available,
passing a new output directory outside the checkout. Review the reports
before native staging. No workflow was created, restored or dispatched.
