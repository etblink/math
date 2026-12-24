# CLA3 candidate contract (2026-12-24)

**Status: GREEN** ([record](CLA3_GREEN_2026_12_24.md)). All earlier gates are GREEN and assessed (last: [CLA2](CLA2_GREEN_2026_12_24.md)). One job, no artifacts consumed. Sentinel `BFSS_CLA3_STRICT_PASS`,
44 `MODULE … PASS` lines, 3 `CONTROL … REJECTED as expected` lines. All 37 CLA2 modules are rebuilt from the same blobs; seven modules are new.

**Setting.** Original paired SU(2) model, `q(f) = (1/16) Σ_α ‖Q_α f‖²` on the smooth core, `J_jk` the full rotation generators, distinct axes `o, i, a, b, a', b'`.

- `D` is the set of core functions lying in some finite-dimensional `J`-stable space `W` of core functions, such that every nonzero stable subspace of `W` contains some `v ≠ 0` with `J_oi v = w v`,
  `J_ok v = −i J_ik v` for `k ≠ o, i`, and `(J_ab + J_a'b') v = N v` for some `N ≥ 3`. **`N` may differ from subspace to subspace.** `D` is the heavy space.
- An eigenvector with eigenvalue `l` is an `L²` limit `u` of `f_n ∈ D` with `Q_α f_n → k_α`, such that `(1/16) Σ_α ⟨k_α, Q_α g⟩ = l ⟨u, g⟩` for all `g ∈ D`.

**Main statement** (`HeavySector.heavy_sector`), for every choice of axes:

1. `D` is a linear space and is **not zero**.
2. There is a smallest eigenvalue `l₀`, and `l₀ > 0`.
3. Every eigenspace is finite dimensional, and only finitely many eigenvalues lie below any bound.
4. The eigenvectors span a dense subspace of the `L²` closure of `D`.

So the charge form, closed starting from `D`, has purely discrete, strictly positive spectrum there.

| New module | Roots | Content |
|---|---|---|
| `MixedTypes` | `form_nonneg`, `shifted_nonneg`, `meets_sup`, `square_comm_spinor` | an invariant form is nonnegative if it is so on one vector of every stable subspace; sums of good spaces are good |
| `HeavySpace` | `good_sup`, `exists_hamiltonian`, `heavy_bound`, `heavy_totallyBounded` | `D` is linear; `Σ Q_α²` commutes with rotations on the core; the CLA2 bounds on all of `D` |
| `FormSpectrum` | `emb_injective`, `eig_finite`, `eig_discrete`, `eig_complete` | closed form with compact embedding, abstractly |
| `HeavySpectrum` | `heavy_positive`, `heavy_spectrum`, `heavy_eigenvalue_pos` | application to `D` |
| `HeavyRaise`, `HeavyNonzero` | `raise_minor`, `cyclic_meets`, `heavy_ne_bot` | `D ≠ 0` |
| `HeavySector` | `heavy_sector` | the main statement, using upstream definitions only |

**Controls, run in the gate.** Each of these edits must make the proof fail to compile: `N ≥ 2` in place of `N ≥ 3`; a plus sign in the 2×2 minor that raises `N`; a symmetric matrix in place of the antisymmetric one in the
proof that `Σ Q_α²` commutes with rotations. They show that the check can say no, not that the edited statements are false.

**Limits.** GREEN would not give:

- **a spectral gap or a ground state of the Hamiltonian.** Types with `N ≤ 2` are untouched, among them the rotation-invariant ones, where any zero mode lies (ZMI1). `l₀` belongs to the heavy sector only and is not computed;
- that these eigenvectors are eigenvectors of the **full** closed Hamiltonian. The form is closed starting from `D`, not from all core functions. That both closures agree on the sector is A;
- gauge invariance of any eigenvector: `D` contains functions that are not gauge invariant;
- the identification `N = λ₂ + λ₃` (classical, not formalised), or that `D` is dense in the sum of all sectors with `λ₂ + λ₃ ≥ 3` (A);
- physical claims.

**Local evidence (L):** [receipt](cla3_local_receipt.json), exact [qualifier](qualify_cla3.py), all modes. Workflow:
[`bfss-cla3-heavy-sector-strict.yml`](../../.github/workflows/bfss-cla3-heavy-sector-strict.yml), dispatch-only, main-only. Argument: [route note](CLAIM_A_ROUTE_2026_12_23.md).
