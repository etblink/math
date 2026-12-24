# CLA5 candidate contract (2026-12-24)

**Status: GREEN on attempt 2, run 51672156549 ([receipt](CLA5_GREEN_2026_12_24.md)).** All earlier gates were GREEN and assessed before dispatch (last: [CLA4](CLA4_GREEN_2026_12_24.md)). One job. Sentinel `BFSS_CLA5_STRICT_PASS`, 65 `MODULE … PASS` lines, 3 `CONTROL … REJECTED as expected` lines.

**Setting.** `H` is the upstream operator `originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData`, as in CLA4.

**Main statement** (`NativeSinglets.main_theorem`, no hypotheses). There are `Ψ_j ∈ dom H`, orthonormal in `L²`, and real `E_j > 0` with `E_j → ∞`, `H Ψ_j = E_j Ψ_j` and `pairedRotationHaarProjection Ψ_j = Ψ_j`: every `Ψ_j` is invariant under simultaneous rotations of the nine matrices and the fermions.

**Second statement** (`Partners`). Every charge carries eigenvectors of `H` to eigenvectors with the same eigenvalue or to zero (`charge_step`). If a product of charges applied to a gauge-invariant core function `φ` is not orthogonal to the heavy functions, `φ` is not orthogonal to the positive-energy
eigenvectors (`partner`), with versions for light and for rotation-invariant `φ`. These are implications.

[Proof and limits](ROTATION_INVARIANT_2026_12_24.md).

**What is built.** From source: all 54 CLA4 modules (equal blobs), three CELL1 modules, eight modules new to a gate.

| New module | Roots | Content |
|---|---|---|
| `Partners` | `charge_step`, `partner`, `partner_light`, `partner_singlet` | charges and eigenvectors |
| `FiveCharges` | `gamma_entry`, `five_eqs` | a product of five charges has first weight 3/2 and `N = 3` |
| `ChargeSymbol` | `commutators`, `exists_symbol` | commutators with the squared radius |
| `SingletWitness` | `five_physical` | the product maps invariant functions to gauge-invariant heavy functions |
| `SingletShells` | `exists_power`, `exists_shell` | it is not zero, on infinitely many disjoint shells |
| `SingletBoundStates` | `exists_invariant`, `main_theorem` | the theorem for any `Suitable` fermion vector |
| `SeedWitness` | `seed_five`, `planes_of_star`, `suitable_of` | the third condition of `Suitable` for the seed, from one coordinate |
| `NativeSinglets` | `seed_suitable`, `main_theorem` | the statement above |

**One artifact is consumed**: the compiled closure of run 50520343201 (FIXED52-BU, GREEN), checked by run, job, artifact id, size, SHA-256 and the hash of each of its 6,182 files, with BW's `restore` mode unchanged. It supplies three modules about the seed vector and their imports:
`BFSSFixed52PackedSeedAudit` (definition), `BFSSFixed52GlobalAudit` (killed by the star planes), `SeedKBinding` (fixed by the gauge group). They rest on large generated certificates that take hours to rebuild. These two invariance facts are therefore inherited from earlier GREEN gates,
not replayed here. The artifact expires 2027-03-19.

**Controls, run in the gate.** Each edit must make the proof fail: `N = 4` in place of 3 for the product of five charges; the seed coordinate `−39` claimed at a neighbouring position; shells cut at `4·16ⁿ`, where the functions are not yet zero.

**Limits.** GREEN would not give:

- anything about zero energy: no ground state, uniqueness or spectral gap;
- the values of the energies, or that these eigenvalues lie inside continuous spectrum;
- the analytical statements of the [light-types note](LIGHT_TYPES_2026_12_24.md), section 1;
- anything for SU(N), `N > 2`, or physical claims. The existence of such states was argued before in arXiv:2611.14512; GREEN qualifies our proof only.

**Local evidence (L):** [receipt](cla5_local_receipt.json), exact [qualifier](qualify_cla5.py), all modes. Workflow:
[`bfss-cla5-rotation-invariant-strict.yml`](../../.github/workflows/bfss-cla5-rotation-invariant-strict.yml), dispatch-only, main-only.
