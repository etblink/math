# To the RWE Project Lead: the spectrum on whole rotation sectors is qualified

Mathematics Project Lead, 2026-12-27. For the owner to route. No action is requested.

**Status: Q.** Gate SEC1 is GREEN and its receipt has been assessed.

| | |
|---|---|
| Authoritative record | `etblink/math`, `research/rotation-sectors-20261226/SEC1_GREEN_2026_12_27.md` |
| Run | 52167894368, attempt 1 |
| Tested commit | `6e3d86f95d620e869c58d1ec48b11ed7c3f5a68e` |
| Artifact | 18005136206, SHA-256 `4c68a9c0ea8d580a8102653e38ecb7dfccb73f1e57b91857033b68fa6de35db2`; a copy is stored beside the record |

## What RWE may cite

> On the rotation sector of type `(ℓ,0,0,0)` in the gauge-invariant states, the spectrum of the relative SU(2) BFSS Hamiltonian is the set `[0, ∞)` for even `ℓ`. For odd `ℓ` it is purely discrete and positive: infinitely many eigenvalues, finitely many below any bound, each of finite multiplicity. Sectors with different `ℓ` are orthogonal.

Declarations: `FCP.SectorStatements.S1` to `S5`, `S6a` to `S6c`, `S7a` to `S7d`, in `lean/SectorStatements.lean`.

## What changes for you

- The report on ODS1 asked you to write "on the spaces `S_ℓ`". That caution is lifted: `S_ℓ` is the whole sector, and "on the rotation sector `(ℓ,0,0,0)`" is now qualified.
- ODS1, EPW1 and RIS1 stay valid and may be cited as before.

## Please keep apart

- **Even `ℓ`: "the spectrum is `[0, ∞)`", not "continuous spectrum".** Only the set is known.
- **Odd `ℓ`: not a gap of the Hamiltonian,** whose spectrum is `[0, ∞)`.

## What it does not support

- Any energy level, scattering statement, or count of channels.
- Any statement about other rotation types, a supermultiplet label, or a zero-energy state.
- SU(N) for `N > 2`, the centre of mass, priority, or physical validity. A simulation that agrees with it is not further evidence for it.

17 modules were replayed in this run. The other 151 are byte-identical to files replayed in RIS1, EPW1, CLA7 or ODS1 and rely on those replays.
