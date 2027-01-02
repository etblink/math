# BMN weighted mass-column covariance — 2027-01-02

Parent: 3be31d13305d6d562d6baa31056f76461164eea4 (native cone
recovery and exact rational-angle control). This closes the standalone
algebra obligation identified in that checkpoint, not the native
smooth-core operator obligation.

## Exact results

For R orthogonal with R diag(w) = diag(w) R, and
S G_i = (sum_j R[j,i] G_j) S, put
B(x) = sum_i w_i x_i G_i T.
If S T = T S, then S B(R^transpose x) = B(x) S.

MassCov.lean proves the weighted contraction and this intertwiner.
PlaneWeights.lean proves, for every real t, orthogonality of the
exponential of the skew generator E_78 - E_87, commutation with
diag(w) (w_i = 2 for i<3 and -1 otherwise), and fixed untouched
columns. Indices are zero-based. SpinPolar.lean proves that the
spin-column relation implies commutation with the polarization
G_0 G_1 G_2 and specializes the mass intertwiner to this plane.

ChargeColumn.lean proves the abstract noncommutative column transport
given S P = B S and U q_b = (sum_n S[n,b] q_n) U.
AssembleMass.lean proves the corresponding statement after summing
over any finite color type, for all real t and coordinates. The only
covariance hypotheses are the spin-column and fermion-column relations.
These are explicit premises; the theorem is not an unconditional
statement about the original BFSS/BMN operators. The factor mu/6 can
be introduced by scalar linearity, but has not been bound to the
literal source. No claim about the massive square or uniqueness is
made on the strength of this module alone.

## Verification

Actual strict builds (lean -j 2 -DwarningAsError=true -o MODULE.olean
MODULE.lean) and stock leanchecker -v MODULE passed for all five
modules, using the Mathlib prebuilt cache at the pinned commit below.
The 15 printed theorem roots have precisely the three standard axioms.
The successful compiler logs and checker output are retained verbatim.
The earlier PlaneWeights attempts (plane1.log, plane2.log) failed;
the first had singleton orientation/lemma arguments wrong, the second
a matrix exponential elaboration mismatch. The final source fixes
them using an explicit change and a local transparency option;
no heartbeat increase. Objects are not supplied.

Lean 4.34.1, 5045d0056413266e57c625dcd7c365b10e377c52.
Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
The replay script is syntax checked but not executed as a separate
fresh-directory trial. It requires the pinned Mathlib/package cache
and Lean binary directory. No project objects are required for these
five standalone files.

## Next

Bind to native G18HBD5/7/8 and G18HBD11: complexification of the
real coefficient matrices, actual theta column transport, literal mass
position/fermion operator on the smooth core. Compose with G18HBD19;
complete the native consumer replay and physical-domain angular
projection. The partial native replay in the parent checkpoint is not
a completed replay. Scope: local exact (L) algebra, no qualification
promotion. No changes to main, qualification workflows or existence
track.
