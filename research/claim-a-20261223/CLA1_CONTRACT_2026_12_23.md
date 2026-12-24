# CLA1 candidate contract (2026-12-23)

**Status: GREEN**, run [51503355189](https://github.com/etblink/math/actions/runs/51503355189) ([record](CLA1_GREEN_2026_12_23.md)). Prepared when all earlier gates were GREEN and assessed (last: [ZMI1](../zero-modes-20261223/ZMI1_GREEN_2026_12_23.md)). One job; no artifacts
consumed. Sentinel `BFSS_CLA1_STRICT_PASS`, thirteen `MODULE … PASS` lines. Three ZMR1 modules are rebuilt from the same blobs.

**Main statement** (`SliceField.frozenEnergy_type_bound`), original paired SU(2) model, smooth compactly supported core.

- Freeze one colour `c` at `x_{·c} = r e_o`, `r ≥ 0`; the other two colours, `y ∈ ℝ¹⁸`, stay free.
- `X` is a set of core functions that satisfy the raising conditions `J_oa v = −i J_ia v` (`a ≠ o, i`), are eigenvectors of `J_oi`, and have `(J_ab + J_a'b') v = N v`, for two disjoint planes that avoid `o`.
- `W`, the space generated from `X` by all rotation generators, is finite dimensional.

Then for every `f ∈ W`:

    √2 r (N − 2) ∫ |f|² dy  ≤  ½ Σ ∫ ( |p f|² + 2 r² |z f|² ) dy  +  ∫ ⟨f, B(r e_o ⊗ e_c) f⟩ dy.

The sum runs over the eight directions `k ≠ o` and both free colours. `B` is the original massless fermion field. For highest-weight vectors of type `λ`, taking `o, i` as the first plane
and `(a,b), (a',b')` as the second and third, `N = λ₂ + λ₃`. `X` may contain several vectors, so states spread over several copies of a type are covered.

| Module | Root | Statement |
|---|---|---|
| `WeightRestriction` | `generated_eq` | rotations fixing `o` already generate `W` from `X` |
| `CompressionBound` | `form_bound` | a form bound on vectors of weight `N` extends to the finite-dimensional space |
| `FrozenInequality`, `FrozenForm` | `fermion_bound`, `frozen_form_bound` | sharp fermion bound by projections; oscillator and fermion bounds joined |
| `FrozenSource` | `oneBody_trace`, `fermionField_rankOne` | the constant −10 for the original gamma matrices; `B(r e_o ⊗ n)` as a quadratic form |
| `SliceBound` | `slice_frozen_bound` | `h ≥ √2 r (J_ab + J_a'b' − 2)` on a slice, all core functions |
| `GeneratorRelations` | `gen_commutator_ne` | rotation relations of `J`, from the canonical relations |
| `TypeBound`, `SliceTypeBound` | `type_bound`, `slice_type_bound` | the frozen energy commutes with rotations fixing `o`; the bound on `W` |
| `SliceField` | `quad_eq_field`, `frozenEnergy_type_bound` | main statement, with the original field and ordinary integrals |

**Limits.** GREEN would not prove Claim A. It covers one direction `e_o`, one basis colour and one slice, and compares with the *frozen* energy, not with the charge form `q`. Whether the core contains
such `X` for a given `λ` is not shown; without one the statement is empty. No gap, existence, uniqueness, sector or physical claim.

**Cost.** 102 OAI modules are built from source (ZMI1 built 446). Workflow:
[`bfss-cla1-frozen-type-bound-strict.yml`](../../.github/workflows/bfss-cla1-frozen-type-bound-strict.yml), dispatch-only, main-only.
**Local evidence (L):** [receipt](cla1_local_receipt.json), exact [qualifier](qualify_cla1.py), all modes. Argument: [route note](CLAIM_A_ROUTE_2026_12_23.md).
