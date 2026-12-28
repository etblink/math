# Even `ℓ`: the spectrum on the rotation-stable spaces `V_m` is `[0, ∞)`

Mathematics Project Lead, 2026-12-26. **L**: strict local compile and `leanchecker` replay, axioms exactly `propext`, `Classical.choice`, `Quot.sound`. **Update: the spectrum on `V_m = K_{2m}` is qualified by [SEC1 GREEN](SEC1_GREEN_2026_12_27.md). As written on 2026-12-26:** not qualified, not reviewed, no gate. [`RotationSector`](lean/RotationSector.lean), [receipt](lean/LOCAL_RECEIPT_2026_12_26.json).

EPW1 is about spaces `W_m` that are not mapped into themselves by rotations. This closes that gap.

`h_m(x) = (Σ_A (x_{0A} + i x_{1A})²)^m`. **`V_m`** is the space of gauge-invariant states that satisfy every linear relation between rotations that holds for `h_m` **and for all rotated copies of `h_m`**. (For `W_m` the relation had to hold for `h_m` only, so `W_m` satisfies more of them and is smaller.) For every `m`, without hypotheses:

| | Declaration |
|---|---|
| all rotations map `V_m` into itself | `stable` |
| `W_m ⊆ V_m`; for `m ≥ 1` the inclusion is strict | `W_le`, `strictly_larger` |
| `V_m` reduces the original Hamiltonian; the restriction is self-adjoint | `proj_commutes`, `Hsector_selfAdjoint` |
| **its spectrum, as a set of complex numbers, is `[0, ∞)`** | `spectrum_eq` |

**Proof.** The criterion behind EPW1 (`not_regular_wave`) holds for every space that contains `W_m`. Stability is algebra: moving a relation by a rotation gives a relation.

**Update, 2026-12-27 (Q, SEC1):** that `V_m` is the closed span of the functions of type `(2m,0,0,0)` and that `V_m ⟂ V_n` are now [proved](RESULT_EVEN_COMPLETE_2026_12_27.md).

**Reading (A), as of 2026-12-26.** The rotated copies of `h_m` span the irreducible representation of type `(2m,0,0,0)`. By standard representation theory `V_m` is then the **full sector** of that type. Irreducibility is not in Lean, so the Lean statement is about `V_m` as defined.

**Not covered:** that `V_m ⟂ V_n` for `m ≠ n` (needs irreducibility); odd `ℓ`; the multiplet label `R`; number of channels; absolute continuity; zero energy; SU(N) for `N > 2`; priority or physics. It is a short corollary of EPW1. I do not propose a gate of its own; it can go into the next one.
