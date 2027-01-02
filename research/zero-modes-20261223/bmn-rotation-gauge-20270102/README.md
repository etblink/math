# Rotation-gauge commutation: finite color contraction, CAR and orbital action

Parent 02fd712074d395162731c1e56ff2dc28867a22c6. Local exact (L).
The execution environment was reset; all previous project objects and
local receipts were lost. The 80-module native replay snapshot remains
on GitHub at 2acb26aa1752a0aef0b2672aaa73b29c9de1f476; the prior
90/132 progress was observed but no later object receipt survived.
The new modules use the pinned Lean and Mathlib cache without any
project dependency or reconstructed project object. They address the
rotation-gauge commutation obligation independently of the expensive
native replay.

* GaugeContraction: If U q[a,c] = (sum_d R[d,c] q[a,d]) U and
  R R^T=1, then U commutes with sum_c q[a,c] q[b,c]. Consequently U
  commutes with the whole color-diagonal spin bivector, and with its
  exponential for arbitrary real t. No spin skewness needed for
  commutation (only for unitarity of the rotation).
* GaugeLabels: exact paired-label reindexing of the original double
  sum: coefficient is K[a,b] if colors coincide and zero otherwise;
  each term has the original factor 1/4.
* GaugeCAR: nonzero scalar CAR at one spin suffices to infer R R^T=1
  from the invertible gauge intertwiner. The mixed anticommutator gives
  R^T R=1, then square-matrix direct finiteness gives R R^T=1.
  Thus no independent adjoint-matrix orthogonality theorem is needed.
* GaugeRotation: combines these results for the labeled exponential.
* GaugeOrbital: coordinate rotations and color transformations commute
  by finite distributivity, and commuting orbital and fiber actions
  imply preservation of pointwise gauge-fixed sections.

All five modules passed strict compilation and stock leanchecker, 12
printed theorem roots using only standard axioms (some use a subset).
The failed drafts are retained. No qualification promotion.

## Native binding

Source pin 37a740297b4384a8d01ec8803aec9baa5f005786:
- P3AuxHardyG18GFermionRotation.lean: planeMatrix, planeK,
  planeFiber_apply.
- P3M4LB1SOriginalSource48SkewMatrixFockBivector.lean:
  originalSource48BivectorK is the literal double sum with 1/4.
- P3AuxHardyG18HBD4PairedThetaConjugation.lean:
  normalized_paired_theta is sqrt(2) times pairedAlgebraData.theta
  on the actual pairedLabelEquiv.
- SU2BFSSSource48NormalizedFockGammaProbe.lean:
  sourceNormalizedGamma_pairwise_CAR.
- GaugeCore.lean: GaugeData.fermion_adjoint, invariantCore_equivariant.
  Matrix orientation is R[d,c] = M.adjointCoefficient g c d.
  The gauge unitary gives the invertible bounded CLM U.
- CovariantFields.lean: spatialColor_boson and
  colorConjugate_coefficient give colorPull. G18HBD8:
  orbitalPlaneIsometry_apply gives spatialPull (R^T on coordinate
  vectors).

NativeGaugeRotation.lean.txt is an uncompiled candidate applying the
checked labeled theorem to actual planeFiber, and may need elaboration
repairs. In particular the real/complex scalar instance and native CAR
translation need checking. The orbital and pointwise fixedness
instantiations still need their actual source imports, including the
converse from pointwise equivariance to invariantCore membership
(reuse D3B's pullback/fiber a.e. argument). Rotation commutation
alone does not discharge Haar integration or Fourier compatibility.

## Replay

Same pinned Lean 4.34.1 and Mathlib
d13f23b723b8a846827a245b89c10fc7d3f11612 as parent, only Mathlib
cache and this source set required. Put source directory and cache on
LEAN_PATH. In order:
  GaugeContraction GaugeOrbital GaugeLabels GaugeCAR GaugeRotation
for each run lean -j 1 -DwarningAsError=true -o MODULE.olean MODULE.lean
and leanchecker -v MODULE. The actual first GaugeContraction attempt
used -j 2; the successful builds used -j 1. Fresh replay not executed
as a separate trial. No change to main or existence track.
