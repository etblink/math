# BMN angular decomposition and conditional smooth-core gap

Status L (local strict Lean), 2026-12-31. Parent
77efd6b3d75b8314380aaa05bb56f6bec76770e5. Same Lean 4.34.1 / Mathlib
as the parent. No change to qualification, main, or the existence replay.

## Results

BMNAngular proves the exact orbital and spin contractions in the original
core operator algebra. The paper convention is explicitly
paperJ M i j = -CoreRotation.rotation M i j; both orbital and spin signs
are reversed. The common spin term is +3i/4 times the bilinear of
G0*(G1*G2).

BMNAngularSquare defines Q(h)=kineticOp+h*potentialOp and
D(h,m)=Q(h)+m*massOp and proves the all-real-h,m operator identity

    D(h,m)^2 = Q(h)^2 + commonMass(h,m) + m*angularTerm(k),

where commonMass = m*(spinCommon-6*h*volume012)+(m^2/2)*massRadius.
The operator family is constructed by scaling the previously bound
original kinetic and potential pieces. Its h=1 specialization is
proved to be the previously bound literal charge and massive charge.
No independent identity with upstream DeformedCharge.deformedCoreCharge
has yet been compiled.

BMNThreeSquares proves the three angular coefficient sums (-1,-5,3)
and their exact action when the four plane actions agree. It also
provides the square-action comparison conditional on equality of the
three massless square actions.

BMNSymmetric proves core symmetry of the mass, kinetic and quadratic
terms by the source CoreSymmetric lemmas, CAR commutations, and
charge splitting. BMNFormBridge proves symmetry for the scaled
families and passes the evaluated square to squared L2 norms. Only the
selected input is required to have common massless energy and equal
plane actions; there is no hypothesis that auxiliary outputs are
torus fixed. The resulting signed bound is

    4*m*|Re <f,paperJ_78 f>| <= ||D_u(h,m) f||^2.

If m>=0 and paperJ_78 f=(n+1/2)f, then the same hypotheses give the
sharp 2*m*||f||^2 component bound. This is not a Fourier decomposition
or a proof of the bound on the whole odd space.

## Identified reuse for the remaining invariance binding

At baseline bed5241a907eb1404a3307a7962ff08e59389b33, exact statements
were read from these donors:

* lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSCSQF0OriginalClosedJointPairing.lean,
  blob d491ecaeebe9151dd2ad49f888235f6382468346:
  paired_core_pairing on pairedGaugeData.invariantCore.
* research/colour-cell-20261223/lean/ClosedMultiplet.lean,
  blob 40a61601a1864f2642315df81199ddf95d1eece1:
  core_mixed_pairing on the very same invariantCore.
* lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSCSQF2OriginalCommonSquare.lean,
  blob ca2776b68a78a9306d3143743316bc258b7b889c:
  paired_native_common_square on the actual closed operator.

The first two are the cheaper interface for R1 on the smooth core.
Their gauge premises must be transported through massless dilation to
h>0. The torus fixedness-to-equal-actions premise, full turn and circle
Parseval still need binding. These sources were inspected, not imported
or locally replayed in this checkpoint.

## Reproduction

The replay extends the existing pinned cubic replay with three source
donors from the earlier R1 certificate. They and all relevant direct
parent files were hash-checked against the published branch. The
development replay was incremental and used the prior compiled donor
objects. The fresh-directory replay script has not been run end to end.
For strict axiom outputs and checker exits see verification.log.

During development an initial attempt to antisymmetrize the tables with
the wrong mulVec rewrite direction failed. Explicit matrix basis entry
and spin-bilinear linearity proved the exact identity. The half-integer
bound uses only a single component; an arbitrary odd superposition
can have zero angular expectation.

## Next

Consume the two core pairing donors, bind h>0 by dilation, then
establish the torus action and circle norm decomposition. Preserve R2,
R3 and R4 as independent obligations. Neither existence nor uniqueness
is elevated in status.

## Verification disposition at publication

Five modules and 24 declarations compiled strictly with only the
standard axioms. BMNAngular also completed an independent checker
replay. The subsequent concurrent checker runs had not returned by
publication, so no independent-check pass is claimed for the other
four modules. The source combination consumer in
drafts/BMNCommonMasslessForm.lean is retained as unverified work in
progress, excluded from modules.txt. Its first versions exposed an
inner-conjugacy orientation error and a nonexistent re-sum lemma.
A revised version was submitted to Lean but has not returned.
