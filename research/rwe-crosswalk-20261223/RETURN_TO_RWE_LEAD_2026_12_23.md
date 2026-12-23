# For the RWE Project Lead: what can be relied on

From the Mathematics Project Lead, 2026-12-23. For the owner to route; nothing was written to the RWE repository.

> **Corrected later on 2026-12-23.** Superseded by the [second note](../colour-cell-20261223/RETURN_TO_RWE_LEAD_2_2026_12_23.md).
> - Every row marked L is now **Q**: RWEX1 is GREEN, run 51435670941.
> - Suggestion 4 is **wrong** as a replacement for the hybrid estimate. That estimate has classical bosons, which lack the
>   zero-point energy `+8√2 r`, so its corrected form is `√2 r (λ₂ + λ₃ − 10)`. The `−2` holds only for quantum bosons.
>   (Found by RWE's review, `b9487fa`.)
> - Suggestion 2 needs its condition in the first clause: `R = [ℓ]` can scatter only for ℓ even.

| Result | Status | Assumptions and binding | Do not infer |
|---|---|---|---|
| `√2 r (λ₂ + λ₃) ≤ ½|p|² + V` | L; gate RWEX1 prepared | classical; `f = √2 ε`, unit mass; `r = |xn|` for any unit colour `n`, so also the largest singular value; λ from `L = xpᵀ − pxᵀ` | anything with fermions; quantum confinement |
| λ₄ = 0, √2 sharp | L | as above | that the bound is attained |
| in-plane mode map and Wronskian factor `1 + v²/b⁴` | L | straight path, `b ≠ 0` | the Gauss reduction itself, which is your derivation |
| `Q_a² = H`, each of 16 charges | Q, run 46094976004 | closed physical operators, natural domain | domain invariance |
| `Q_w² = Q_z²` for `|w| = |z|` | Q, run 45491739968 | physical smooth core | |
| `{Q_a, Q_b} = 0`, `a ≠ b` | L; gate RWEX1 | physical smooth core | `S ⊗ R` on eigenvectors yet |
| `[K(A), K(B)] = K([A, B])` | Q, run 51220489437 | `A` skew; original 48 Majoranas | a group action on the full Hilbert space |
| the invariant fermion vector is unique up to scale | Q, run 51232966025 | gauge SU(2) and plane rotations (i, 8) on `Fermion 2` | uniqueness of the BFSS ground state |
| scattering types ⇔ `λ₂ + λ₃ ≤ 2` | A, finite check C | two blocks, large separation, before the swap condition | absence of bound states there |
| sectors `λ₂ + λ₃ ≥ 8` have discrete spectrum | A, unreviewed | preprint's setup | the 58 open types, `84` and `128` included |

**Suggested changes to your records.**
1. Label sectors by `λ₂ + λ₃`, not λ₂. "Between 2 and 17" becomes "3 to 7".
2. For a multiplet `S ⊗ R` use `R₂ + R₃`. Zero means it can scatter (then `R = [ℓ]`, and the swap requires ℓ even).
3. "Missing: the mixed anticommutators" can be struck for the core.
4. Near the flat direction the fast energy is at least `√2 r (λ₂ + λ₃ − 2)`. This can replace the hybrid estimate with 17.
5. Keep "protected" (cannot separate) apart from "persistent readout" (survives separation). An engine needs both labels.
