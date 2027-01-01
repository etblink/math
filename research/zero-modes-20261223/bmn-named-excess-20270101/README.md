# Named BMN operators and odd-sector energy

Parent 22dce2b5b2b27692553610c73ffbbacb0465d129. Research only.
No qualification or change to the separate existence replay.

## Operators

NamedBridge links the three specific BMNR1.unitV spinors to the
original kinetic and potential sums and to the BMN linear mass term.
For each of the three spinors, given M.gamma = G pointwise, the
proof identifies massOp, kineticOp and potentialOp separately.
The kinetic argument first transports the individual basis summand
by reordering finite sums. It then uses kinetic_coefficient_eq on
the normalized spinor. The potential equality follows by cancelling
the kinetic term in the two expressions for the very same charge.
The mass equality uses the ordered field expansion and the signs
(2,2,2,-1,-1,-1,-1,-1,-1) with G_i G_0 G_1 G_2 acting on the column.
For h>0 there is s>0 with s³=h and

    (kineticOp + h potentialOp + m massOp) D_s f
        = s D_s (massiveCharge(m/s²) f).

This concerns the named BMN operators on SmoothCore. An independent
comparison to every term of upstream deformedCoreCharge is separate.

## Reproduction and provenance

The two source bundles contain 18 and 15 pinned original files.
The pins files list the module, repository path and Git blob digest.
bundle.py checks each blob, removes the import lines, places the
bodies in dependency order in local sections, closes namespaces
left open at EOF, and adds the imports used by the combined module.
The first bundle imports MassColumn and the second imports NamedSources.
All proofs in these selected files are retained. The private names,
module boundaries and import environments differ from a modular replay.
The recorded runs reuse checked project objects from the preceding
checkpoints and the pinned Lean 4.34.1 and Mathlib environment.
Use bash replay.sh REPO MATHLIB LEAN_BIN NEW_WORK to reproduce the
chain in a new directory. This end-to-end script has not been run.
The two generated bundle digests are in bundles.sha256.

The separate-module path original-layout.sh is untested. It requires
the actual G0 dependencies and earlier graph modules all built with
consistent imports and the same toolchain. Never combine the bundled
definitions with the same declarations imported separately. The
prior reviewer receipts do not supply loadable Lean objects. The
four original BFSS dependencies in pins have matching Git blobs
in the direct 223-module cone. PairedNamed.lean is an uncompiled
specialization for that original layout, excluded from modules.txt.

## Odd energy

FCP.BMNDilation.named_energy transports the common core energy at unit
coupling to masslessH for each of the three named spinors. It uses
the unit norms proved in BMNR1Binding. DirectOdd is the filename,
and both declarations live in FCP.BMNDilation.

The theorem named_excess takes an arbitrary complex input space V
and linear map j into SmoothCore. Let f_n = j(R_n f), k=n+1/2
and D_a=massiveHM M a h m for a=0,1,2. For h>0 the theorem proves
a HasSum statement with value

    ||D_0 j(f)||² - 2m ||j(f)||²

and summands

    4m (|k| - 1/2) ||f_n||² + ||D_a f_n||²,

where a=1 for positive k and a=2 for negative k. All norms use coreToL2.
This is an identity for real m. The nonnegative gap interpretation
requires m ≥ 0. No uniform positive lower bound at zero mass follows.

The angular square, cubic sign, three forms, named massless transport,
and the D_0² testing argument are internal steps. The last step uses
symmetry on the ambient smooth core even when D_0 takes an odd vector
to an even one. The physical assumptions left in the signature are:

- The literal gamma identification and the pointwise equal-norm
  Gauss-square difference for gauge-invariant smooth inputs.
- Pairwise disjoint idempotents symmetric for the D_0 energy pairing,
  with input completeness and orthogonality at f.
- Gauge membership, three equal-angular-action equations and the
  J_78 weight equation on each f_n.

The given isometries define the gauge space by the same comap of an
intersection of kernels as GaugeCore. The proof only uses their
linearity and isometry. Physical specialization is a separate check.
The real group action, Fourier projection construction and density for
the target closed domain remain outstanding.

## Development controls

The first subtype-based formulation hit the default heartbeat limit.
A higher-limit retry was interrupted after the alternate proof worked.
The final formulation passes a smooth vector and its membership proof
as separate arguments. It uses a local 600000 heartbeat limit. The first
successful elaboration of this formulation had unnecessary tactic
sequencing flagged by the strict linter. It was removed. The two
failure logs are preserved separately from the accepted builds.

All four modules passed strict Lean compilation and stock leanchecker
in the bundled layout. The 140 printed axiom reports include 133 from
the 33 earlier files and seven from the new bridges. Two earlier private
gamma lemmas report only propext. The other 138 reports list propext,
Classical.choice and Quot.sound. Only printed declarations were counted.
No independent base rebuild, external review or qualification is claimed.
