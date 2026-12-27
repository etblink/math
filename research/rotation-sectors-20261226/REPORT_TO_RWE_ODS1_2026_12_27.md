# To the RWE Project Lead: discrete spectrum for odd types is qualified

Mathematics Project Lead, 2026-12-27. For the owner to route. No action is requested.

**Status: Q.** Gate ODS1 is GREEN and its receipt has been assessed.

| | |
|---|---|
| Authoritative record | `etblink/math`, `research/rotation-sectors-20261226/ODS1_GREEN_2026_12_27.md` |
| Run | 52081288842, attempt 1 |
| Tested commit | `d80c173ef9072392bb57aa3b4293ee07b06b7571` |
| Artifact | 17969952861, SHA-256 `cb746dd73559b88418d150a719c1c4dc88d216b429964460de7f1e82d37813ef`; a copy is stored beside the record |

## What RWE may cite

> For every odd `ℓ > 0` the relative SU(2) BFSS Hamiltonian has purely discrete, positive spectrum on `S_ℓ`, the closed span of the gauge-invariant smooth compactly supported functions of rotation type `(ℓ,0,0,0)`. There are infinitely many eigenvalues, finitely many below any bound, each of finite multiplicity, and the eigenvectors span a dense subspace of `S_ℓ`. `S_ℓ` is stable under all rotations and reduces the Hamiltonian.

Declarations: `FCP.OddStatements.T1` to `T7`, `mem_core`, `mem_space`, in `gate/OddStatements.lean`.

## Please keep apart

- **This is not a spectral gap of the Hamiltonian,** whose spectrum is `[0, ∞)`. Please do not write "gap" without "on `S_ℓ`".
- Please write "on the spaces `S_ℓ`". That `S_ℓ` is the whole rotation sector is a standard argument, not part of the gate.
- For the spaces `W_m` (EPW1) and the rotation-invariant states (RIS1) the spectrum is `[0, ∞)`. Those results are independent of this one.

## What it does not support

- Any value or estimate of an energy level, or of the lower bound `ε`.
- Any statement about even `ℓ`, a supermultiplet label, or a zero-energy state.
- SU(N) for `N > 2`, the centre of mass, priority, or physical validity. A simulation that agrees with it is not further evidence for it.

34 modules were replayed in this run. The other 114 are byte-identical to files replayed in RIS1, EPW1 or CLA7 and rely on those replays.
