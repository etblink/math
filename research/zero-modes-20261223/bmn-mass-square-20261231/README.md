# BMN massive-charge square: first native core identities (2026-12-31)

Status **L (local strict Lean)** only. This is separate from the source-recovery
replay and does not change the status of existence or uniqueness. Parent
research checkpoint: `f1c39afeefe76f09d41312885a99875f0d87346e`. Upstream
baseline: `bed5241a907eb1404a3307a7962ff08e59389b33`.
Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
No workflow was dispatched, and main is not modified.

## Mathematics

Write Q for the literal all-spinor charge at a normalized one of the three R1
spinors, x for the source position multipliers, and p for the source momenta
(-i derivative). Let L be the perturbing operator formed from the real
coefficients b_i = s_i gamma_i T v, where s=(2,2,2,-1,-1,-1,-1,-1,-1).
The CAR convention is {theta_r,theta_s}=delta_rs, not twice delta.

- `BMNMassAlgebra.mass_square` uses the existing `RotationAlgebra.linear_anti`
  rather than a second independent normal-order proof. It proves L² =
  (1/2) sum_c,i s_i² x_ic² when the coefficient Gram is diagonal. The same
  file proves the exact mixed kinetic/mass and multiplication-potential/mass
  anticommutators in an arbitrary complex algebra with the stated relations.
- `BMNMassCore.mass_square_core` and `massive_square_core` bind this to the
  original smooth-core operators with `CoreRotation.core_relations`, for any
  N and AlgebraData. The perturbation is defined using the literal repository
  gamma table; the original Q is `sourceAllSpinorCharge M (unitV k)`.
  Thus D=Q+mL has D²=Q²+m crossTerm+(m²/2) massRadius. The middle term is
  precisely the source-coefficient normal-order expansion, **not yet** the
  complete evaluated BMN angular plus cubic formula. This is h=1 only.
- `BMNMassSpinBase.unit_mass_gram`, `unit_skew_contraction`, `unit_trace`
  turn the previous integer numerator calculations into exact unit-spinor
  formulas. The `bracketTwo` definition explicitly vanishes on coincident
  axes. The full ordered cubic tensor is not proved; the base file's
  opening comment names the larger intended calculation.
- `BMNMassRows.unit_gamma_row` and `unit_gammaTwo_row` bind both rows to the
  original AlgebraData definitions under the exact gamma identification
  hypothesis, including the coincident-axis case. `unit_cyclic_sorted`
  proves the coefficient -6 for the ordered triple 0,1,2, and zero at every
  other strictly increasing triple.
- `BMNMassContraction.spinBilinear_transpose` explicitly retains the CAR
  trace; discarding it without the trace-zero hypothesis would be wrong.
  `spinBilinear_double_skew` and `differentiated_term` justify the
  normalized kinetic/mass cross term. `BMNMassKinetic.kinetic_mass_normalized`
  evaluates both its coordinate-momentum part and its fermion part in the
  abstract Weyl-CAR representation. Its scalar term uses x_j p_i order;
  the paper's J has the opposite sign to CoreRotation.rotation. Do not
  silently identify the two.
- `BMNMassKineticCore.kinetic_mass_core` binds that normalized kinetic
  formula to the actual source smooth core. `kinetic_coefficient_eq` identifies
  its coefficient with the normalized combination of the literal upstream
  `RotationAlgebra.kin` under the same gamma-identification hypothesis.
- `BMNMassChecks` proves three actual negations: incorrect unweighted
  Gram, incorrect numerator scale, and reversed cubic sign. These are
  stronger evidence than tactic nonmatching.

## Reproduction

Eight new modules, 32 printed declarations, only propext, Classical.choice
and Quot.sound. All eight leanchecker invocations exited 0.

`donors.txt` lists exact source blobs and module paths; `previous.txt`
pins the three preceding R1 files. All the donor blobs were checked against
the local sources with git hash-object. `replay.sh` builds the small source
closure in a temporary directory from a checkout, with the pinned Mathlib
cache supplied by the caller. It checks the per-module counts of standard
axioms and runs the independent Lean checker. The actual development replay
was incremental: Core and gamma/R1 donors were reused from the preceding
local replays, new source donors were compiled in this session, and every
delivered new module was compiled strictly and checked. The fresh-directory
script is provided for reproduction, but was not itself run end to end.
No archived project object is needed in this closure.

## Failed approaches and next step

A direct all-triples kernel computation timed out at the default heartbeat
limit; a split 243-lemma computation was interrupted rather than raise
resources or duplicate the earlier smaller certificate. Reuse the sorted
identity and the alternating colour-coordinate contraction instead.
A direct literal-core cross-term unification timed out; applying the
general anticommutator before each relation binding solved it. The initial
algebra and contraction lint/rewrite failures were repaired instead of
relaxing strict checking.

Next: split the h-dependent source charge into its kinetic and quadratic
potential fields, evaluate the scalar potential-mass cross term using the
sorted cubic identity and alternating colour tensor, and identify the
kinetic-mass formula with the actual angular plus common fermion term.
Then use the existing common massless square and gauge/torus invariance,
prove the form identities and transfer the odd estimate. The R1 bound is
not yet proved for the original massive charge. R2 through R4, domain
closure, and the massless-to-massive rank comparison remain separate.
