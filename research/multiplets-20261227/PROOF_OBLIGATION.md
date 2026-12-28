# The discrete part, with the odd sectors (obligation)

Mathematics Project Lead, 2026-12-27. Written before the proof (commit `8d6ed2da4ec301e9b8f60c9e6e74a95f75eda075`). **Status, same day: M1 to M4 are proved locally (L)**, see the [result](RESULT_2026_12_27.md). No gate is prepared.

**Comparison with what is qualified.** CLA7 gives the smallest closed charge-stable space `K` that contains the *heavy* functions; on it the spectrum of `H` is discrete and positive. By the [light-types note](../claim-a-20261223/LIGHT_TYPES_2026_12_24.md) (A), its complement holds the multiplets `S ⊗ R` with `R = (ℓ,0,0,0)` and the zero-energy states. That note expected a new idea for odd `ℓ`. ODS1 and SEC1 have since given discrete spectrum on the *sectors* `(n,0,0,0)`, `n` odd. Not yet compared: what the charges make of these sectors.

**Idea.** `44 ⊗ (ℓ,0,0,0)` contains `(ℓ+2,0,0,0)`, of the same parity. So a multiplet with odd `ℓ` contains an odd sector, and `H` acts on a multiplet through the multiplicity space only.

**Target.** Let `K⁺` be the smallest closed subspace of the gauge-invariant states that contains the heavy core functions **and** the core functions of odd type, and is stable under the sixteen closed charges. For the original `H` and charges, without hypotheses beyond the choice of axes in CLA7:

| | Obligation |
|---|---|
| M1 | `K⁺` reduces every charge and `H`. On `K⁺` the spectrum is discrete and positive: finite multiplicities, finitely many eigenvalues below any bound, complete eigenvectors, all at least some `ε > 0`. |
| M2 | `K⁺` contains the space `K` of CLA7 and every sector `K_n`, `n` odd. |
| M3 | On the complement of `K⁺` the spectrum of `H` is still `[0, ∞)`, and every zero-energy state lies there. |
| M4 | One `ε > 0` bounds the eigenvalues in **all** odd sectors from below. Below any energy only finitely many odd sectors have an eigenvalue. (Statement of the Mathematics Assistant's `COMMON_ODD_SPACE`.) |

**Separate, analytical:** `K⁺` is the sum of all positive-energy multiplets except those with `R = (ℓ,0,0,0)`, `ℓ` even. Whether `K⁺` is strictly larger than `K` is not claimed.
