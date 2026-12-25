# Experiments

Numerical and exact finite checks used to choose the construction. **None of this is evidence for the theorem.** The proof does not cite these files, except that the integer sum in `seed_valley_overlap.py` is proved again in Lean.

| Script | What it does | Result (2026-12-25) | Label |
|---|---|---|---|
| `seed_valley_overlap.py` | exact weight of the invariant fermion vector `s` on the lowest heavy level at the axis `e_(8,0)` | `4/1287`, for both signs of the axis | C |
| `hamiltonian_identity.py` | squares each original charge symbolically over the Clifford algebra, integers only | equals `−½Δ + V + Y` plus gauge generators; signs and factors as in PROOF | C |
| `dump_inputs.py` | Clifford relations; number of states of the 16 light fermions that are invariant under the SO(8) fixing axis 8 | one; none is invariant under SO(9) | numerical kernel dimension |
| `scalars.py` | the identities for `V`, `∇V`, `ΔV` at three random rational points | hold | C, at those points |
| `valley_projection.c` | `Z(x) = p(Y(x)/\|x\|) s` on the full `2²⁴`-dimensional space, single precision | table below | numerical |
| `constants.py` | the constants of the pointwise estimate | see [PROOF](../PROOF.md) | arithmetic |

`valley_projection` (needs `/tmp/gamma.bin`, `/tmp/seed.bin` from `dump_inputs.py`):

| Point | `√V/\|x\|²` | `\|Z\|²` (`4/1287 = 0.00310800`) | `\|(T − e₀)Z\| / \|Z\|` |
|---|---|---|---|
| axis `e_(8,0)` | 0 | 0.00310806 | 4.4e-4 (rounding) |
| random rank one, 1 | 0 | 0.00310788 | 3.9e-4 (rounding) |
| random rank one, 2 | 0 | 0.00310793 | 1.9e-4 (rounding) |
| rank one 1, perturbed | 5.17e-2 | 0.00316508 | 1.02e-2 |
| rank one 1, perturbed | 1.73e-2 | 0.00311367 | 1.16e-3 |

The defect falls like `V/|x|⁴`, not `√V/|x|²`. The proof needs only the weaker rate and does not use this observation.
