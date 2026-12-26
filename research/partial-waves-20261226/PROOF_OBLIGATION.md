# Even partial waves: proof obligation

Mathematics Project Lead, 2026-12-26. Research step after RIS1. **W1 to W5 are done locally (L), see the [result](RESULT_2026_12_26.md). No gate, workflow or qualifier exists.**

## Statement

For `m ≥ 0` let `h_m(x) = (Σ_A (x_{0A} + i x_{1A})²)^m`, a gauge-invariant polynomial of degree `2m` in the nine matrices. Let `W_m` be the gauge-invariant states that rotate exactly like `h_m`: for rotations `g_1,…,g_n` and numbers `c_1,…,c_n`,

> if `Σ c_j h_m(g_j x) = 0` for all `x`, then `Σ c_j g_j v = 0`.

**P1.** `W_m` reduces the original Hamiltonian `H₀`; the restriction is self-adjoint and its spectrum is `[0, ∞)`, for every `m`.
**P2.** `W_m ⟂ W_n` for `m ≠ n`.
**P3.** `W_0` is the space of rotation-invariant states, so P1 for `m = 0` is RIS1.

*Reading (A, not part of the statement):* `h_m` is a highest-weight vector of the rotation type `(2m,0,0,0)`, so `W_m` holds the states of the partial wave `ℓ = 2m` with a fixed magnetic label.

**What it would add.** RIS1 is the case `m = 0`. P1 and P2 give infinitely many mutually orthogonal reducing subspaces, each with the full spectrum `[0, ∞)`. This is the existence half of the row "`(ℓ,0,0,0)`, `ℓ` even" for rotation types of states.

**What it would not say.** Nothing about odd `ℓ`; nothing about the multiplet label `R` (a state of type `(2m,0,0,0)` can sit in several multiplets); no uniqueness of channels, no absolute continuity, no zero-energy state, no `SU(N)`, `N > 2`, no priority. Partial waves of this kind are standard in physics ([arXiv:2611.14512](https://arxiv.org/abs/2611.14512)).

## Proof (A)

Let `f` be a trial function of RIS1 at scale `L`: gauge and rotation invariant, supported in `L/2 ≤ |x| ≤ 4L`, `‖Q²f − Ef‖ ≤ δ‖f‖`, for one charge `Q` with `Q² = H₀`. Put `u = h_m f` and `g = h_m Qf`.

1. `u ∈ W_m`, because `g_j(h_m f) = h_m(g_j ·) f`.
2. `Qu − g = [Q, h_m] f`, a matrix of size `|∇h_m| ≤ C L^(2m−1)` times `f`. Also `Qg − Eu = [Q, h_m] Qf + h_m (Q²f − Ef)`.
3. `‖u‖² ≥ c L^(4m) ‖f‖²`. By invariance of `f` the norm does not change if `h_m` is rotated, so it may be replaced by the mean over the 72 ordered pairs of axes. With `M = x xᵀ` and `T = tr M`: `Σ_{a≠b} |M_aa − M_bb + 2i M_ab|² ≥ (8/9) T²`, because `M` has rank at most 3 and so `tr M² ≥ T²/3`.
4. So `‖Qu − g‖` and `‖Qg − Eu‖` are at most `(C/L + Cδ)‖u‖`.
5. If `H₀ − E` were bounded below by `c` and onto on `W_m`, take `φ ∈ W_m` with `(H₀ − E)φ = u`. Then `‖u‖² = ⟨Qu − g, Qφ⟩ + ⟨Qg − Eu, φ⟩`, and `‖φ‖`, `‖Qφ‖` are at most a constant times `‖u‖`. For large `L` and small `δ` this is impossible. This includes `E = 0`.
6. For `E < 0` use CLA6 and that `W_m` reduces `H₀`.

No property of the valley is used beyond RIS1. No Laplacian of `h_m` and no gradient of `f` is needed, because only first commutators with one charge occur.

## Obligations

| | Content | Donors |
|---|---|---|
| W1 | joint kernels of operators commuting with a self-adjoint `H` reduce it; step 5 | `ReducedSpectrum` |
| W2 | RIS1 trial functions with `L` as large as wanted, with support and invariance | `Trial`, `Invariance` |
| W3 | `h_m`: smooth, gauge invariant, bounds, step 3 | `actualColor_*`, `FullRotations.space_onto` |
| W4 | charge of `h_m f` | upstream `charge_multiplier`, `principalSymbol` |
| W5 | assembly, P1 to P3 | `WholeSpectrum`, CLA6 |

A gate is not planned until W1 to W5 are done locally, read by someone else, and the owner has seen a contract.
