# Paired Fock full turn

Parent a0a919348081aa69106071347f4e0546fd62e15d. Research only.

Joint.lean proves paired_volume for the actual pairedTheta definitions,
without any assumed creator, annihilator, or phase identities. The proof
uses the original F1 square and CAR results, the F2 imaginary Majorana
definition and creator_adjoint. The normalization cancels exactly.
The mode index is colorModeEquiv (j,c), so the adjacent spin labels
match the two operators of one mode.

Theorem parity_ket gives the eigenvalue (-1)^S.card for every occupation
set S after fockCoordinates and fockBFSSUnitary. It follows from number_basis
and a permutation proof for all 24 mode indices. Thus the sign includes
the vacuum and both parities without enumerating occupation subsets.

Theorem turn_ket combines this with sourceSpin_full for every i < j.
Its explicit hypothesis M.theta = pairedTheta selects the representation.
The original G1A pairedAlgebraData_theta is definitional pointwise.
The entire pairedAlgebraData construction is outside this replay.
Only the fermionic factor is covered. Orbital pullback on SmoothCore,
gauge preservation, covariance, Fourier projections and domain control
remain separate. No uniqueness or qualification change follows.

## Replay

Use the parent finite-spin replay directory and its exported PATH and
LEAN_PATH, then run bash replay.sh REPO from that work directory.
The 15 additional dependencies in deps were built as separate modules.
prefix.py checks the G1A blob, extracts through pairedTheta_odd, drops
an unused open of BFSSSU2Full, replaces imports and closes the scopes.
This avoids importing the full gauge and irreducibility development.
The declarations retain their public names. Do not import the extracted
prefix and the full G1A file together.

The accepted run reused the parent objects and prebuilt Mathlib.
An experimental combined dependency build was stopped in favor of the
separate builds. The failed development logs include temporary sorryAx
reports from unsuccessful elaboration and are excluded from evidence.
The replay script was syntax checked only.
