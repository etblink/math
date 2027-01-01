# Literal BMN dilation transport and paired gauge-square source cone

2027-01-01. Parent c758e90396143f03d1a607801322b5a0913f9664.
Local Lean status L for 26 printed declarations. Physical R1 odd-sector
estimate and uniqueness remain unqualified.

## Mathematical result

Write D_s f(x) = sqrt(s^d) f(s x), d = finrank_R (Boson N), s > 0.
The literal SmoothCore N is stable under this map. CoreDilation proves
that it is complex linear, surjective, preserves coreToL2 inner products
and norms, transports each source coordinate derivative by s and each
position by 1/s, commutes with fixed fermion action, and preserves
pointwise equivariance for arbitrary real-linear spatial and complex-
linear fiber actions. The Jacobian is that of the actual volume measure,
not an assumption about the dilation.

SourceDilation splits AlgebraData.charge by its two literal summands,
then sourceAllSpinorCharge by the weighted kinetic K_w and quadratic
V_w. It defines L_c with arbitrary constant linear mass coefficients
c(i,beta), using the same color index on the position and fermion
factor. It proves K_w D_s = s D_s K_w, V_w D_s = s^(-2) D_s V_w,
L_c D_s = s^(-1) D_s L_c on this core. In particular, with h=s^3,

  (K_w+h V_w+m L_c) D_s f
    = s D_s (sourceAllSpinorCharge M w f + (m/s^2) L_c f).

For m=0, the squared norm of the literal weighted charge is scaled by
s^2. No unit-spinor assumption is needed for this transport. The
statement is parameterized by positive s, not yet formally quantified
over arbitrary positive h using the positive cube root. The actual BMN
mass coefficients still need to be instantiated; the theorem does not
assert the massive square identity or lower bound by itself.

## Checks and reproduction

Lean 4.34.1 commit 5045d0056413266e57c625dcd7c365b10e377c52, Mathlib
and all package pins as in the immediately preceding checkpoint.
Both new modules were compiled with warnings as errors and checked
with stock leanchecker, using the project objects of the preceding
fresh-directory verified replay. All 16 + 10 printed declarations
have only propext, Classical.choice, Quot.sound. The exact command used
for each was lean -j 2 -o MODULE.olean MODULE.lean (both source files
set warningAsError and autoImplicit explicitly); then leanchecker -v
MODULE. Logs are included. During development the position pair
transport was corrected using a real scalar field identity; redundant
tactic and deprecated name warnings were removed rather than suppressed.
The new whole-chain replay recipe is provided but has not been rerun
end-to-end in a new directory for this checkpoint. Pinned base objects
were reused, not independently rebuilt.

    bash replay.sh /path/to/etblink-math /path/to/pinned/mathlib /path/to/lean/bin /path/to/new-output

## Actual gauge cancellation and remaining bindings

The source cone for existing basisSquareCore and mixed_anticommutator
has been fully mapped: 230 exact committed project sources, each matching
the source-recovery receipt. See paired/README.md. Three modules built
in the initial local experiment with differing object hashes under
different flags; the replay was stopped. No paired gauge-square theorem
or full cone has been checked in this experiment. Updated build recipe
passed preflight only.

drafts/GaugeDilation.lean is an UNCOMPILED draft of the pointwise
equivariance-to-invariantCore step, with the actual GaugeCore source
definitions. It is intentionally excluded from the verified module
list. Thus pointwise equivariance is proved, but preservation of the
literal invariantCore subtype is not yet formally established here.

Remaining R1: finish the concrete paired-model instantiation or reuse
the direct weighted-square donor; bind the mass coefficients and
positive-h scaling; establish the literal finite rotation action,
input Fourier completeness, energy-form symmetry and graph limits.
The preceding strengthened odd estimate is conditional on these
bindings. No implication of a massless positive odd gap is claimed
from a massive bound that vanishes in the zero-mass limit.

No change to main, the existence replay, model definitions, or
qualification status. R2/R3/R4 remain open.
