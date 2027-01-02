# BMN reference-plane exponential bridge (2027-01-02)

Research branch only. Parent 58978983a510886b870d1d783958353de324f173.
No existence work, native qualification workflow, or main-branch source changed.

## What is proved

ExpBridge.factor_exp proves in any real normed algebra that for K^2=-1,

    cos(t/4) 1 + sin(t/4) K = exp((t/4) K).

It maps the ordinary complex exponential by a continuous real-plane
ring homomorphism z -> Re(z) 1 + Im(z) K. This uses the literal
NormedSpace.exp, with its established equality to Complex.exp.
ExpBridge.action_exp uses pairwise commutation and completeness to
turn the product into exp((t/4) sum K). Hence there is no unknown
scalar phase, time scaling, or inverse hidden in this equality.

Sparse.half_contraction proves the double-sum contraction with +/-1/2
matrix coefficients is exactly 1/4 times the sum of the corresponding
normalized CAR bivectors. It reindexes by an equivalence, uses a
single nonzero summand in each row, and adds the lower triangular
contribution using anticommutation. It does not enumerate Fock matrices.

Plane78 uses the actual finite gamma tables, checking the exact ordered
pairs and their coefficients using kernel-reduced decide. In the
reference plane (7,8), for p=0,...,7 the upper coefficient of gamma7
gamma8 at (p,p+8) is **-1**, and the lower coefficient is +1.
This is important: the diagonal gamma8 is negative on the upper
partner label p+8. Assuming the upper sign positive failed both
the exact coefficient certificate and the ordered list certificate.
The failed log plane1.log is retained as a negative sign control.

With d the normalized Majoranas and K_c,p = -d_(c,p) d_(c,p+8),
there are 24 commuting factors. In color-spin coordinates the
coefficient is precisely one half of gamma7 gamma8 on each color.
The source-style double sum has the factor 1/4 in front; the two
opposite triangle entries add. Plane78.spin78_exp proves

    spinAction d 7 8 t = exp(t * contraction coeff78 d).

No diagonal term or extra phase is inserted.

## Source normalization and older qualified work

The old qualified G18G at 559f64e0ec711ea4fbff4c16401af7716a0f100b
defines planeK by the original Source48 double sum with 1/4
coefficient, using sourceSpinPlaneGenerator = (1/2) gammaTwo.
Its source label map is pairedLabelEquiv (spin,color).
For distinct spatial indices gammaTwo = gamma_i gamma_j.
Our reindexing in (color,spin) order is independent of the paired
source's separate complex-mode order. The coordinate bit in
plane78Equiv is a *half-spin* label, not the source Fock Majorana bit.

SourceExp uses original BFSS Core and SU2RealGammaProbe, alongside the
verified prior SourceBinding. It identifies the source-style
coefficient with coeff78 for AlgebraData 2 satisfying gamma =
FCP.BFSSGamma9.gamma. The transport theorem explicitly retains the two
native interface hypotheses C(e p)(e q) = sourceCoeff78 M p q and
D(e p) = sourceMajorana M p. The actual pairedAlgebraData gamma field
reduces to the exact gamma table (SU2BFSSFullAlgebraDataProbe and
SU2BFSSG1APairedThetaProbe). The two native interface identities
appear definitional or direct consequences of planeMatrix_paired_entry
and the literal normalized source Majorana/pairedTheta definitions.

NativeConsumer.lean.txt is an **uncompiled candidate**, not accepted
proof evidence. It shows the intended literal substitution at G18G
and imports the downstream G18HBD21 cone. The old qualified files in
native-source-pins.tsv were read at the tested G18G commit; this is not
a claim that their entire original import cone was replayed. In
particular original-source compilation of the proposed consumer is
still required before reusing G18HBD19/21 as a theorem about the new
finite action. G18HBD19 concerns the original massless charge. Adding
BMN mass terms and proving their covariance on the correct subgroup
remain separate.

The exponential bridge only removes the fiber-side normalization,
orientation, and phase ambiguity. The full orbital pullback, strong
L2 derivative, gauge-invariant domain, massive-charge covariance and
Fourier graph projection must still be connected. Odd CAR volume
anti-periodicity is not yet an unconditional physical odd-sector gap,
and does not settle BFSS uniqueness.

## Replay

Run bash replay.sh REPO MATHLIB LEAN_BIN NEW_WORK. Donor Git blob hashes
are checked at their exact revisions; new files are in this directory.
The prebuilt Lean 4.34.1 and pinned Mathlib objects are the trusted
base. The script is syntax checked; it has not been executed end to
end from an empty directory. The local checks were incremental.
Failed development attempts are intentionally kept separate from
accepted logs. No native_decide or additional axiom is used in the
accepted new files.

## Measured local checks

The four new modules ExpBridge, Sparse, Plane78 and SourceExp
compiled with warnings as errors and passed stock leanchecker.
Their 19 printed axiom reports use only propext, Classical.choice
and Quot.sound. All six donor research modules and two original
project modules are hash-matched to donors.tsv. RotCore and CARPlane
objects were reused from the immediately preceding strict checked
trial, while the other six donor modules were rebuilt and checked
here. Lean/Mathlib pins are recorded in toolchain.log. SourceExp
specialization needed explicit type B := Op and the existing real
normed algebra instance (removing a redundant local restrictScalars
instance), with bounded 600000 heartbeats and recursion depth 4096.
Several unsuccessful elaboration attempts are preserved, including
a timeout; no failed axiom report is accepted evidence.

SourceExp.sourceExp78_anti proves on v with volume(d) v = -v,
where K is contraction (sourceCoeff78 M) (sourceMajorana M),

    exp((t+2π) K) v = -exp(t K) v.

This is the precise fiber-side link to half-integer Fourier modes;
orbital periodicity and the physical-domain bridge remain necessary.
