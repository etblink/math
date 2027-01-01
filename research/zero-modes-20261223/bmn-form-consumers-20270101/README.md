# BMN odd-sector form consumers and literal source Gram interface

2027-01-01. Parent eafd4ad74f951e92a8e734686342d1abf03720af.
Local strict Lean (L) for the module declarations below, conditional on their
stated hypotheses. The physical R1 estimate and uniqueness remain unqualified.

This development continues bmn-odd-remainder-20270101. The proof uses the
finite energy identity for mutually disjoint idempotent projections symmetric
for the pulled-back energy pairing. In particular, there is no assumption
that D preserves weights or that its output modes have a Fourier Parseval
identity.

## Results

- BMNRealGram: norm square of a finite real-orthogonal sum, real Gram
  polarization and unit real combinations. Mixed complex pairings need
  only have vanishing real part.
- BMNFormOrthogonality: diagonal energy invariance gives real pairing
  invariance. For a finite set of mode indices, exact identity
  E(f)=E(f-sum P_i f)+sum E(P_i f).
  Positivity gives finite Bessel; it entails summability of the
  component energies and an upper bound by E(f).
- BMNOddRemainder: weight n+1/2, highPart excludes n=0,-1. The
  exact comparison is E_n = 4m|n+1/2| s_n + r_n, where r_n is the
  selected nonnegative auxiliary energy. Given input Parseval, the
  strengthened bound is
      2m ||f||² + 4m sum_high ||P_n f||² + sum_n r_n <= ||D f||².
  The proof includes summability of the high part and residual, and
  a scalar graph-limit consumer.
- BMNEquality: at positive m, equality at 2m times the input norm square
  forces every high component and every selected auxiliary residual to
  be zero.
- BMNModeAverages: complex pairing invariance follows from diagonal
  invariance. Finite sums of actions with inverse-paired conjugate
  coefficients are symmetric for the energy form. Symmetry passes
  through convergence of the graph images of finite approximants.
  Input-only Parseval follows from HasSum of the orthogonal mode vectors.
- BMNDilationTransport: abstract homogeneity consumer. With the stated
  scaling laws K(+1), P(-2), L(-1), the massive charge at h=s³ maps
  to s times the charge at h=1 and mass m/s². The massless form scales
  by s² given the input norm isometry.
- BMNSourceGram: imports the literal original Core and L6G3 source modules.
  Under equality of basis-square actions and vanishing mixed
  anticommutators on one input, the actual sourceAllSpinorCharge M w
  of any unit real w has squared norm exactly M.coreForm f. No premise
  involving gauge fixation of outputs is needed.
- BMNOddControls: concrete opposite-weight cancellation, sharpness of the
  coefficient 4 for the high-weight term in the scalar comparison, a
  counterexample to omitting output form symmetry, and the obstruction
  to replacing real with arbitrary complex coefficients.

The only two BFSS source donors used in the strict replay have their
original blob hashes in donors.txt. All other imports are Mathlib or
modules in this directory. Eight new modules, 31 printed declarations.

## Remaining source and analytic bindings

The uncompiled draft BMNPairedSourceGram supplies the two source_gram
premises from the literal existing paired-model theorem statements:
- BFSSCSQE0OriginalCoreEnergy.lean, basisSquareCore, blob
  42e8396605ef90b96f4434f3df1fb7c2f8eca547;
- MixedAnticommutators.lean, mixed_anticommutator, blob
  421ce7846feed5395328ad496f3a1579920be8bc.

Both take pairedGaugeData.invariantCore. Their dependency closures are
not among the two compiled donors here. The draft is excluded from
modules.txt. This distinction matters: actual paired-model discharge
of the premises has not been checked here. The direct weighted square
donor BFSSCSQE0b0WeightedSquareTransport.weightedSquarePoint is an
alternative to the mixed-Gram route.

The previous massive square and form binding live in BMNAngularSquare
(blob 5a2c65165855349fb1b17e277f4cad119aceb6f2) and BMNFormBridge
(blob 482e3955f414598595cd1aa5391dde69f27b7bd7).
They still need composition with the concrete SU(2) instantiation,
unit spinors and literal h>0 dilation, including gauge invariance of
the scaled input. The finite circle action must supply form invariance,
projection laws, graph-image limits and completeness of the input
modes. The highPart sum must be identified with the norm of the high
weight projection, and appropriate core graph-density and limit
bindings must be completed. No unbounded operator theorem is claimed
by these abstract consumers. R2, R3, R4 unaffected.

## Reproduction

Lean 4.34.1 commit 5045d0056413266e57c625dcd7c365b10e377c52.
Mathlib and package commits in base-pins.txt. Rebuild in an unused directory:

    bash replay.sh /path/to/etblink-math /path/to/pinned/mathlib /path/to/lean/bin /path/to/new-output

Uses pinned existing Mathlib and package objects; no independent full
base rebuild or base object-list digest comparison. The recipe verifies
source donor Git blob hashes and compiles all ten project modules
with warnings as errors. It checks the eight new modules' printed
axiom counts and runs stock leanchecker on both donors and all eight
modules. The recorded fresh-directory invocation used a fixture holding
the two exact pinned donor sources; no project objects were present.

During development, initial failures included a reversed projection
symmetry rewrite, absolute-value parsing without separation, an obsolete
Lean if lemma and a residual ring simplification in coreForm. These
were resolved before the successful strict builds. The negative controls
are proved counterexamples to relaxed statements and scalar sharpness
controls, not claims of actual high-weight BFSS eigenstates.

Evidence: verification.log and the source/recipe digests in SHA256SUMS.
No qualification workflow or change to main or the independent existence
replay is requested.
