# Ordered spin sum and angular sign

Parent d30c3bec689f33c6195f4f6b18fba50e755cb033. Local research.

Table extracts the signed permutation data through pairList and the
table_entries certificate from bmn-finite-spin-20270101/lean/PlaneTable.lean.
Compare copies move and the definition of J from lean/RotationAlgebra.lean
in this research directory, with local namespace and dimension aliases.

Ordered proves that the normalized signed upper pair list sums to
the full ordered bilinear. For each upper pair the two sqrt(2)
normalizations multiply to 2. The partner permutation has no fixed
points, and reversing the pair negates both coefficient and product.
Reindexing by this permutation accounts for both copies exactly.

Compare.paper_match proves for every increasing plane, any finite color
type, compatible real and complex algebra actions, the prescribed sparse
gamma product and distinct-spin anticommutation within each color,

  -J(x,-i D,t) = i (sum K / 4 + sum_c (x_i D_j - x_j D_i)).

The sign agrees with BMNAngularSquare.paperJ and the momentum definition
in CoreRotation. The abstract equality needs no diagonal CAR and no
commutation of position and derivative. It is an algebraic comparison.
The separate module names mean this is not yet a Lean equality between
the imported paperJ and angular declarations. To specialize, transport
the fiber sum to TestFunction.postcompCLM, use gamma_plane and theta_CAR,
and identify sourceP and sourceD with position and coordinateDerivative.
No L2 differentiation, covariance or uniqueness claim.

All three modules built in isolation against the existing Mathlib
installation and passed leanchecker. The four printed reports use
only standard axioms. rejected.log records the failed early scalar
simplification and is outside the accepted build. The previous project
objects were unavailable after restart. The script was syntax checked.
Run bash replay.sh MATHLIB LEAN_BIN NEW_WORK.
