# Native cone recovery and weighted mass-covariance identity — 2027-01-02

Parent 9146c4b81cba3ee6470395cc0e7a20b1e411d447, on the owner-authorized
BMN uniqueness research branch. Research evidence only; no promotion.

## Native closure

Recursively reading imports at tested G18HBD21 commit
37a740297b4384a8d01ec8803aec9baa5f005786 recovered all 134 project
Lean modules, no missing sources. G18G has 110 project modules in its
cone, G1A 48 and normalized Majoranas 31. All 134 original source
Git blob hashes matched the materialized bytes in the initial trial.
A subsequent workspace reset erased that workspace. The manifest was
re-acquired from the same commit after restart. The partial receipt
observed-replay.tsv is a transcription of the nine successful original
tool outputs, not recovered raw logs. All were strict builds and
stock leanchecker, using Lean 4.34.1/5045d0056413266e57c625dcd7c365b10e377c52
and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 prebuilt cache.
Three concurrent jobs (-j 1 each) were used in the initial trial.
The build was deliberately interrupted due to its cost after nine
completed checks; no native endpoint/consumer proof was observed.
No failed module was observed in the native trial. The earlier
source-first proof of the exponential bridge remains L.

replay.py reconstructs the fresh-directory recipe from exact Git
pins (134 native and 11 bridge files); no project objects are supplied.
It was reconstructed following the restart and syntax checked,
not itself executed end-to-end. Run
  python replay.py REPO MATHLIB LEAN_BIN NEW_WORK --jobs 2
with the two exact historical donor commits and the exponential bridge
commit in the repo. The native consumer is still only a candidate.
A larger/longer-lived machine is preferable for this cone. Do not
repeatedly discard a large partial replay before reaching the endpoint.

## Analytical weighted contraction

With the donor column orientation S G_i = (sum_j R[j,i] G_j) S,
let T=G_0 G_1 G_2 and w_i=2 for i<3, -1 otherwise. The source
PotentialBasis.bracketMassMatrix mass field is B(x)=sum_i w_i x_i G_i T.
The orbital action in G18HBD8 sends X to R^transpose X. If R is
orthogonal and commutes with diagonal(w), and S commutes with T,
then

    S B(R^transpose x) = B(x) S.

Indeed R diag(w) R^transpose = diag(w), so summing the two spatial
rotation factors gives sum_i w_i R[j,i] R[k,i] = delta_jk w_j.
The rest follows by finite distributivity and the spin-column
intertwining (multiplying G_i by T on the right). For reference
plane (7,8), R fixes axes 0,1,2 and mixes only equal-weight axes.
Thus the column covariance gives S G_k = G_k S for k=0,1,2,
and therefore S T = T S. This proves the matrix-level implication
on paper, not yet the original smooth-core operator theorem.

Orientation matters. The exact control independently extracts the
signed-permutation matrices from the canonical gamma source and uses
cos(t/2)=3/5, sin(t/2)=4/5; cos(t)=-7/25, sin(t)=24/25.
All 9 coordinate vectors and all 256 matrix entries pass for the
gamma intertwiner and mass field. Mutating the orbital transpose or
the equal-weight property yields 64 nonzero entries over the 9 tests;
mutating the polarization yields 144. The control was actually rerun
after restart, with the exact same output and source hash. This is C,
one rational angle and a basis of coordinates, not an all-angle proof.

Run python exact_control.py PATH/TO/SU2RealGammaProbe.lean
with source blob b9b8192055c70f0d001d7982669b9823c55562ed.

## Remaining steps

1. A bounded strict standalone proof of the weighted contraction,
   plane weights, and fixed gamma polarization (initial local attempts
   were interrupted; the first attempt had simplifier orientation errors).
2. Bind that proof to G18HBD5/7/8 and the literal mass position/fermion
   operator, then combine with G18HBD19 for full massive covariance.
3. Complete the actual native consumer replay and the physical-domain
   Fourier projection. No uniqueness or qualification from this record.
