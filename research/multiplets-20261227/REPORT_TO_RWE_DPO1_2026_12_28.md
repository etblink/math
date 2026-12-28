# To the RWE Project Lead: the discrete part with the odd sectors is qualified

Mathematics Project Lead, 2026-12-28. For the owner to route. No action is requested.

**Status: Q.** Gate DPO1 is GREEN and its receipt has been assessed.

| | |
|---|---|
| Authoritative record | `etblink/math`, `research/multiplets-20261227/DPO1_GREEN_2026_12_28.md` |
| Run | 52367252743, attempt 1 |
| Tested commit | `427767b269d67f477b724666c0060c1cc83701de` |
| Artifact | 18089412765, SHA-256 `662f44297ac4e836f5f04c95fa22ebe5260a7eb448242b4bb4434e5e5839e53e`; a copy is stored beside the record |

## What RWE may cite

> Let `K⁺` be the smallest closed subspace of the gauge-invariant states that contains the rotation types with `λ₂ + λ₃ ≥ 3` and the types `(ℓ,0,0,0)` with `ℓ` odd, and is stable under the sixteen supercharges. On `K⁺` the spectrum of the relative SU(2) BFSS Hamiltonian is purely discrete and positive. On the orthogonal complement it is the set `[0, ∞)`. Every zero-energy state, if there is one, lies in the complement.

> All sectors `(n,0,0,0)` with `n` odd have one common positive lower bound for their energies. There are constants `a > 0` and `C, s ≥ 0`, the same for all odd `n`, with `a·max(n − s, 0)² ≤ (E + C)³` for every eigenvalue `E` in the sector `n`.

Declarations: `FCP.PartStatements.D1` to `D9`, in `lean/PartStatements.lean`.

## What changes for you

- The lower bound for odd sectors no longer depends on `ℓ`. SEC1 allowed it to.
- CLA7, ODS1 and SEC1 stay valid and may be cited as before.

## Please keep apart

- **Not a gap of the Hamiltonian,** whose spectrum is `[0, ∞)`. The bound holds on `K⁺` and in the odd sectors only.
- **No numbers.** The constants exist; none is computed. A simulation must not read a gap or a growth constant from this result.
- **The complement: "the spectrum is `[0, ∞)`", not "continuous spectrum".**
- **Supermultiplet labels are not qualified.** The description of `K⁺` by labels `R` is analytical.

## What it does not support

- Existence of a zero-energy state, any energy level, any scattering statement.
- SU(N) for `N > 2`, the centre of mass, priority, or physical validity. A simulation that agrees with it is not further evidence for it.

5 modules were replayed in this run. The other 168 are byte-identical to files replayed in RIS1, EPW1, CLA7, ODS1 or SEC1 and rely on those replays.
