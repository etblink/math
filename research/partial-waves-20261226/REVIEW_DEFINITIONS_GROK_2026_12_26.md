---
status: complete
---
# Independent definitional reading: WaveStatements and WeightSlice

**Reviewer:** Grok (xAI model family; did not write the files).  
**Date:** 2026-12-26.  
**Commit:** `b7bb298906c93cb0148aaffd1d624d0055ec4804`.  
**Contract:** `EPW1_CONTRACT_2026_12_26.md`.

Adversarial reading of the formal statements against the contract's verbal claims. Lean has already checked the proofs. This reading does not qualify the result.

## Files opened

- `research/partial-waves-20261226/gate/WaveStatements.lean` (blob `49f8b3c2a0c0d83f250695eb7480331859837229`)
- `research/partial-waves-20261226/supplement/WeightSlice.lean` (blob `780f8596a8943d7f0653e2e62ad117282294fffb`)
- `research/partial-waves-20261226/EPW1_CONTRACT_2026_12_26.md`
- `research/partial-waves-20261226/lean/PartialWaves.lean` (Relation, T, W, mem_W, wave, actP)

**Not opened:** `lean/Wave.lean` (w, p, h), `lean/Rotated.lean` (turn, act, space, act_mul), `lean/EvenWaves.lean` (proj, proj_iff, proj_commutes, Hwave), `ReducedSpectrum.lean`, and the three HBD files listed in the request. The rotation-convention calculation below is therefore incomplete; the answer to question 2 is marked "not fully determined" for the pairedRotationAction comparison.

## Answers

### 1. Definition of W_m

Yes. `mem_space` states exactly the relational definition claimed in E1. A vector `v` is in `W (wave m)` if and only if, for every finite family of rotations `g_j` and coefficients `c_j`, whenever `sum_j c_j * value m (g j) x = 0` for all `x`, then `sum_j c_j • pairedRotationAction (g j) v = 0`. The function `value` is the polynomial `h_m` evaluated at the coordinates turned by `g`. The proof of `mem_space` is a direct rewriting of `mem_W` from `PartialWaves.lean`.

### 2. Rotation convention

**Not fully determined.** `turned` applies the matrix entry `R l k`, so the coordinates are transformed by the transpose of the spatial matrix of `g`. The action on functions in `PartialWaves.lean` uses `turn (space g) x`, which is the same matrix applied in the same order. Whether this matches the convention in `pairedRotationAction` on states cannot be confirmed without opening the HBD32 file. If the conventions differed, the definition of `W_m` would still be the intended one relative to the action used in the statements themselves, but it would not automatically match an external convention for the rotation action on L2 states. This is a remark, not a defect in the statements as written.

### 3. S1 to S7

- **S1.** States what the contract claims: `W_m` reduces `H₀`. The projection `proj m` is the orthogonal projection onto `W_m`, is idempotent and symmetric, and commutes with `H₀` on the domain. No hidden hypothesis.
- **S2.** States that the restriction `Hwave m` is self-adjoint. `mem_domain` and `apply` confirm that the domain of `Hwave m` is exactly the part of the domain of `H₀` that lies in `W_m`, and that the operator acts as `H₀` there. The completeness assumption is discharged by the existing instance. No hidden hypothesis.
- **S3.** Exactly the claim "the spectrum, as a set of complex numbers, is `[0, ∞)`". The quantifiers are correct: the existence of an everywhere-defined bounded two-sided inverse for `Hwave m - z` is equivalent to `z` not lying in `[0, ∞)`. The inverse is two-sided, bounded and everywhere defined. No hidden hypothesis. The space is not zero: `exists_ne_zero` in `WeightSlice.lean` shows `W_m` is nontrivial for every `m`.
- **S4.** States the approximate-eigenvector claim of the contract. No hidden hypothesis.
- **S5.** States orthogonality of distinct `W_m`. No hidden hypothesis.
- **S6.** States that `W_0` is the space of rotation-invariant states. No hidden hypothesis.
- **S7.** States that `W_m` is mapped into itself by all rotations if and only if `m = 0`. The proof rewrites `stable_iff`. No hidden hypothesis.

No statement holds trivially because a space could be zero. `exists_ne_zero` excludes that possibility.

### 4. S7 and WeightSlice

Yes. `stable_iff` says that all rotations map `W_m` into itself if and only if `m = 0`. For `m ≥ 1` the space is therefore not rotation-stable, hence not an isotypic sector. Every step needed for that conclusion is proved in the file: `exists_flip` produces a rotation that conjugates `h_m`, `exists_orthogonal` produces a rotation that carries the whole space to its orthogonal complement, and `exists_ne_zero` shows the space is nontrivial. The argument does not rely on an external characterization of isotypic sectors; it uses only the relational definition and the stability criterion.

### 5. Overstatement

The contract does not claim anything that S1 to S7 do not say. The title uses the words "the spectrum … is `[0, ∞)`" and S3 states exactly that. The section "What GREEN would not give" correctly notes that S7 excludes the full rotation sector for `m ≥ 1`, and that nothing is said about odd `ℓ`, the multiplet label, uniqueness of channels, absolute continuity, zero-energy states, or higher `SU(N)`. Nothing is missing from that section that the statements themselves would have claimed.

## Verdict

**PASS WITH REMARKS**

The formal statements say what the contract claims. The only remark is that the rotation-convention comparison with `pairedRotationAction` was not fully determined from the files opened. This does not affect the internal consistency of the statements. No statement says something other than claimed. This reading does not qualify the result.

Exact pins: commit `b7bb298906c93cb0148aaffd1d624d0055ec4804`; this record on branch `review/epw1-definitions-grok-20261226`.
