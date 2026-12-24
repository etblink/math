# Colour-cell confinement: independent assessment

Mathematics Project Lead, 2026-12-23. Labels: **Q** CI-qualified, **L** local Lean and replay, **A** analytical, **C** computation.

> **Update, later on 2026-12-23.** CELL1 is GREEN ([record](CELL1_GREEN_2026_12_23.md)): items marked L below are now Q. The zero-mode argument has been
> reviewed and is prior art ([audit](../zero-modes-20261223/ZERO_MODE_AUDIT_AND_ESTIMATE_2026_12_23.md)).

## Verdict

| Claim | Verdict | Status |
|---|---|---|
| **A.** Compact resolvent for `λ₂ + λ₃ ≥ 3` | Sound. I tried to break every step and could not. | A; read by its author, Gemini and me |
| **B.** Same for types not in `S ⊗ [ℓ even]`, gauge-invariant states | **Sound as stated.** One sentence of its proof is wrong; the conclusion is not. | A, with C below |
| **C.** Multiplets `S ⊗ R`, `R ≠ [ℓ even]`, have discrete positive spectrum | Sound, given Spin(9) covariance of the multiplet form | A; its operator half is now L |
| Trivial kernel for `λ₂ + λ₃ ≥ 3` | Neither review had it. True by a [separate argument](ZERO_MODES_ARE_ROTATION_INVARIANT_2026_12_23.md). | A, algebra C |

None of A, B, C is qualified. Together they settle, at status A, the 58 types that the
[earlier bound](../rwe-crosswalk-20261223/SECTOR_BOUND_LAMBDA2_PLUS_LAMBDA3_2026_12_23.md) left open.

## Where I differ from the reviews

**1. Gemini's correction of B is right about the proof and wrong about the claim.** The half turn gives `ℓ` even on 44 + 84 and `ℓ` **odd** on 128, so
the sentence "a type-λ vector in `S ⊗ [even]`" is false for the 128 part. But over all ℓ the two spaces contain the same types with the
same multiplicities:

    ⊕_{ℓ odd} 128 ⊗ [ℓ]  ≅  ⊕_{ℓ even} 128 ⊗ [ℓ].

*Proof.* Both are induced from the stabiliser `K` of a line `{±û}`, and differ by the sign character `ε` of `K/Spin(8)`. Every Spin(8) type `ν` in
128 is half-integral, so `ν₄ ≠ 0`, and elements of `K` outside Spin(8) send `ν₄` to `−ν₄`. Every `K`-irreducible in 128 is therefore
induced from Spin(8), hence unchanged by `ε`. ∎ An exact count agrees up to `λ₁ = 14`. The control fails as it should: 44 + 84 is
**not** symmetric between even and odd. So Claim B excludes exactly the set it said. The reviews used two labels for one representation,
the orbital ℓ and the superspin ℓ. Both are valid; a record must say which it uses.

**2. A sign that was assumed, not computed.** B needs the half turn to send the filled heavy state at `û` to **plus** the one at `−û`. With a minus sign the
excluded bosonic types would be the wrong ones. Computed on the 2¹⁶-dimensional heavy space, with the light parity in the same
convention: the sign is **+** ([script](checks/half_turn_sign.py)).

**3. What B adds.** Among types with `λ₂ + λ₃ ≤ 2` it excludes exactly these (count up to `λ₁ = 14`, [output](checks/scattering_types_output.txt)):
`(odd,0,0,0)`, `(even,1,1,0)`, `(odd,1,1,1)`, `(odd,2,0,0)`. For half-integral types it adds nothing: all with `λ₂ + λ₃ ≤ 2` occur.

**4. No bounded unitaries are needed for eigenvalues.** Gemini's construction `U_a = sgn(Q̄_a)` is correct, but it needs functional calculus for
unbounded operators, for which I know no Mathlib donor. On `Dom H` the closed charges anticommute directly. That is proved in Lean
(L), with a consequence: a finite-dimensional positive eigenspace has dimension divisible by 256.

## Points checked in Claim A

- `J_j` depends only on `xᵀx`, so it preserves the type. The cut state is not gauge invariant, and nothing later needs it to be: the form
  identity holds on the full smooth core (Q) and the IMS identity for any finite partition.
- Near the origin a radial cut-off must be added explicitly. Gemini's `J_in = sin θ(|x|)` does it.
- `B(y) ≥ −8√2|y|` for rank ≤ 2, and `t ≤ 2/√3` in general, rechecked on 600 random matrices with separate code (C). Largest cell
  half-angle for `N = 3`: 7.125°. With `η = 0.1`, `ε = 0.02` the constant is `c = 0.148`.
- The additive constant prevents any kernel statement from this bound alone. That part of both reviews is right.

## Obligations

| Obligation | Already qualified | Dischargeable with donors | New mathematics |
|---|---|---|---|
| **P1** Spin(9) action, gamma covariance | charges covariant under each `(i,8)` rotation, on the core (HBD19, 46516193293); unitary action on `L²` (HBD20, 46522202111; HBD32, 46725550333); compact group they generate (HBD31, 46700379686); covariance of `H` with domains (HBD29, 46660593979) | naming types by `B₄` weights; branching and the weight bound `ν₁ + ν₂ ≥ λ₂ + λ₃` | none |
| **P2** form identity | `massless_coreForm_energy` on the **full** core (42325087575); potential = wedge form (P2C0, 43169341680; RWEX1) | explicit `B`: frozen spectrum and `min spec B` (finite Clifford algebra) | none |
| **P3** core, closed form, operator | self-adjoint closed charges (NAG2, 46059907504); `A_a² = H` with domains (CSQ-F2, 46094976004); Haar projection onto invariants (HBD33, 46738603756) | projection onto type λ and the reduced form | none |
| **Cell IMS** | gauge-invariant partitions (GM5E7, 45201004845) | upstream `coreForm_ims` takes any finite partition; the cells and their gradient bound must be built. Claim B also needs a gauge-averaged version | none |
| **Linear-moment compactness** | **yes** (corrected 2026-12-23): `core_linear_moment_totallyBounded` (42318037096) and its closure form (42320696105), November 6. This row first said only the quadratic case was. | CELL1 re-proved it for any confining weight; that generality is what is new | none |
| **Weyl action, neutrality** | no | finite fermion computation; sign checked here (C) | none known |
| **Clifford relations** | on the core (RWEX1, 51435670941) | **done on closed domains, L**; gate CELL1 | the bounded version needs unbounded functional calculus; avoidable |
| **Trivial kernel** | no | core identity | regularity, or a weak proof |

No obligation needs a new mathematical idea. P1 to P3 are much closer than the reviews assume. The real cost is formalising
representation labels and the frozen oscillator estimate.

## Order I propose

1. Dispatch CELL1. It is ready and does not depend on the rest.
2. The core identity `J_ij = Σ{Q_α, Λ_α}`: finite, and it leads to a statement about every sector.
3. Frozen spectrum and lower bound of `B`, which A and the `≥ 8` bound share.
4. Type-λ projection and branching.
5. Cells and Claim A; then B.

Steps 3 to 5 are a substantial formalisation. RWE need not wait for them if it carries the label A.

## Sources, preserved by pin

- `etblink/relational-world-engine` at `b9487fae19469dab9b41e4f08f44c25fcda75147`: `records/native-carrier-review-claude.md` (blob `4574748c`) and
  `records/native-carrier-review-claude/cell-argument.md` (blob `0dde2b6a`), including the faulty sentence in the proof of B.
- Gemini's review, on `main` at `d43247d2b2f6d9de478313d19edd1573b863b93a`: `records/native-carrier-gemini-cell-review/gemini-cell-review-originals.zip`,
  SHA-256 `38a9e5ac0c48f4756e770ccf469ba3907275ac6aaf12910e05e99ebe987ec777`. Its eight listed checksums verify. Read in full; its script was read, not run.

**Claims that failed, kept on record:** "`g` lies in `S ⊗ [even]`" as an orbital statement (proof of B); "Claim B fails as stated" (Gemini); "−2 replaces the
hybrid estimate" (mine, first return note); "the 58 types are open" (mine, superseded at status A).

**Checks:** [scattering types](checks/scattering_types.py), [half-turn sign](checks/half_turn_sign.py), [zero-mode identity](checks/zero_mode_identity.py), [cell constants](checks/cell_constants.py), with outputs beside them.
