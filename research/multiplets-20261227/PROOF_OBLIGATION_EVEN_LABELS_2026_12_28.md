# The even labels one at a time: proof obligation

Mathematics Project Lead, 2026-12-28. **Carried out analytically on the same day: [proof](EVEN_LABELS_PROOF_2026_12_28.md) (A, read once from outside), with a [numerical test](experiments/README.md) of step E1d. The text below is the original plan.** No gate; separate from DPO1. Notation of the [multiplet note](MULTIPLET_LABELS_2026_12_28.md): `σ_k` is the spectrum of `H` on the multiplets with `R = T_k = (k,0,0,0)`.

## Statement to prove

**E.** `σ_k = [0, ∞)` for every even `k ≥ 0`, **including `k = 0`**.

Known: `σ₂ = [0, ∞)`; `σ_{n−2} ∪ σ_n ∪ σ_{n+2} = [0, ∞)` for even `n ≥ 2` (both **A**).

## Two routes

**Route 1, one rotation type.** For `k ≥ 2`, `σ_k = [0, ∞)` if and only if the type `(k,1,0,0)` has this spectrum (section 7 of the note, **A**). It needs new trial functions of that type and cannot reach `k = 0`.

**Route 2, project the known trial functions on one label.** On positive energies `V(g) = U_S(g)⁻¹U(g)` is a representation of the rotations that commutes with `H` and with all charges. So the projection `Π_k` on the label `T_k` commutes with `H`. (On a spectral window away from 0 it is a polynomial in the `J_ij`, in products `Q_αQ_β` and in `H⁻¹`.) Then it is enough to have:

> **E1.** For every even `k ≥ 0` and `E > 0` there are an even `ℓ ∈ {k−2, k, k+2}`, `c > 0`, and for every `ε > 0` a state `u ≠ 0` in the domain with `‖(H − E)u‖ ≤ ε‖u‖` and `‖Π_k u‖ ≥ c‖u‖`, **`c` not depending on `ε`**.

E1 implies E: `Π_k u ≠ 0` is an approximate eigenvector with error `ε/c`, and `σ_k` is closed. This implication is short and safe.

**Candidates for `u`:** the trial functions `h_m f` of EPW1 (qualified), of type `T_ℓ`, `ℓ = 2m`: `f` invariant and supported far out, `h_m` a polynomial of degree `ℓ`. One first has to make them small errors for `H` itself; EPW1 has them for one charge at a time.

## Why E1 is plausible (heuristic)

`f` has the label 2 up to its part in `K⁺` (section 5 of the note). A charge commutes with `h_m` up to `|∇h_m| ~ |h_m|/L`. So at large distance `h_m` acts nearly on `𝓜` alone, and changes the label 2 to `ℓ−2, ℓ, ℓ+2`. If the light fermions are in the state `n_i n_j − δ_ij/9`, `n` the direction of the valley, the shares are those of `(n_i n_j − δ_ij/9)(n₀ + i n₁)^ℓ` in harmonics of degree `ℓ−2, ℓ, ℓ+2`:

| `ℓ` | share of `ℓ−2` | of `ℓ` | of `ℓ+2` |
|---|---|---|---|
| 0 | | 0 | 1 |
| 2 | 1/44 | 7/26 | 405/572 |
| 4 | 9/130 | 77/221 | 99/170 |

The numbers are [exact](checks/expected_shares.py), and the share of `ℓ` is `7ℓ(ℓ+7) / (4(2ℓ+5)(2ℓ+9))`, positive for `ℓ > 0`. **That they describe the trial functions is the conjecture.** The row `ℓ = 0` agrees with what is known. If the row `ℓ = 2` is right, **the label 0 is reached with the share 1/44.**

## Obligations

| | Content | State |
|---|---|---|
| E1a | the projection `Π_k`: domains, commutation with `H`, on a window `[a, b]`, `a > 0` | **A**, from section 1 of the note |
| E1b | `‖(H − E)h_m f‖` small, not only for one charge | open; donors: `Trial`, `Estimate` |
| E1c | `‖[Q_αQ_β, h_m]f‖ / ‖h_m f‖ → 0` as `L → ∞`, for all `α, β` | open; `‖Q_βf‖ ≤ C‖f‖` follows from `Q_β² = H`. The part `Q_α[Q_β, h_m]f` also contains the off-diagonal potential times `∇h_m`, so the order in `L` must be worked out, or a weak form used as in EPW1 |
| E1d | **the core:** the products `Q_αQ_β` act on `f` at large `L` as on the light state `n_i n_j − δ_ij/9`, with an error that goes to 0 | open; donors: `ValleyCharge`, `RankOne`, `AnchorLevels`, `Channel` |
| E1e | the shares above, and from them `c` | computed; proof easy |

## What would refute it

- E1d fails if the light state of `f` tends to something else, or if a fixed part of `‖f‖²` lies in the 84 or 128 multiplets of `K⁺`. The second cannot happen for energies `E` outside the locally finite set `D`: there the part in `K⁺` of an approximate eigenvector goes to 0. That is enough, because `σ_k` is closed.
- A cheap test before any Lean: evaluate the products `Q_αQ_β` on `f` at one point of the valley for large `L`.

## What E would not give

The kind of spectrum, the number of channels, absence of embedded eigenvalues, zero-energy states, SU(N) for N > 2, priority. The picture is standard in the physics literature on this model; see [light types](../claim-a-20261223/LIGHT_TYPES_2026_12_24.md) for the papers known to us.
