# CLA4 candidate contract (2026-12-24)

**Status: GREEN** ([record](CLA4_GREEN_2026_12_24.md)). All earlier gates are GREEN and assessed (last: [CLA3](CLA3_GREEN_2026_12_24.md)). One job, no artifacts consumed. Sentinel `BFSS_CLA4_STRICT_PASS`,
54 `MODULE … PASS` lines, 3 `CONTROL … REJECTED as expected` lines. All 44 CLA3 modules are rebuilt from the same blobs, and two ZMI1 modules (`PairingDerivative`, `ZeroModeInvariance`); eight modules are new.

**Setting.** `H` is the upstream operator `originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData`: the self-adjoint operator of the closed form `(1/16) Σ_α ‖Q_α ψ‖²` on the gauge-invariant space of the paired SU(2) model.

**Main statement** (`PositiveEigenvalues.main_theorem`, upstream names only). There are `Ψ_j ∈ dom H`, orthonormal in `L²`, and real `E_j > 0` with `E_j → ∞` and `H Ψ_j = E_j Ψ_j`.

**Sharper form** (`PhysicalSpectrum.physical_spectrum`), for every choice of distinct axes. Let `D` be the gauge-invariant heavy core functions (`InD` of CLA3, and gauge invariant), `S` the `L²` closure of `D`, and `E(l)` the set of `u ∈ S` in the domain of `H` with `H u = l u`.

1. `D` is infinite dimensional.
2. `⨁ E(l)` is dense in `S`. Every `E(l)` is finite dimensional.
3. Infinitely many `E(l)` are nonzero, finitely many of them with `l` below any bound. The smallest such `l` exists and is positive.

**Not a new theorem.** The main statement is Theorem 1 of the [October 5 manuscript](../../preprints/Positive-eigenvalues-of-the-relative-SU-2-BFSS-Hamiltonian-October-5-2026/README.md) (family 270). GREEN would qualify our proof for the operator in this
Lean source. It would not certify the manuscript. The match of the two operators was read, not proved. [Comparison](POSITIVE_EIGENVALUES_2026_12_24.md).

| New module | Roots | Content |
|---|---|---|
| `KernelSmoothing` | `smooth_tendsto`, `smooth_fderiv`, `smooth_equivariant` | smoothing with `(1 − |x−y|²/R²)ⁿ` |
| `FiniteCore` | `separated_base`, `exists_smoothed` | the cut-off smoothing has finite rotation type |
| `Approximation` | `exists_approximation` | density in `L²` and in every charge, gauge invariance kept |
| `HeavySplit` | `split`, `rot_invariant`, `heavy_map`, `heavy_split` | finite type = heavy + orthogonal to heavy, for the inner product and the form |
| `OriginalEigenvectors` | `eig_le`, `eig_iff_hamiltonian` | form eigenvectors are the eigenvectors of `H` |
| `PhysicalNonzero` | `physical_ne_bot`, `physical_infinite` | `D` is infinite dimensional |
| `PhysicalSpectrum`, `PositiveEigenvalues` | `physical_spectrum`, `main_theorem` | the statements above |

**Controls, run in the gate.** Each of these edits must make the proof fail to compile: the image in place of the kernel in the orthogonal splitting; a plus sign in the invariant `(Z·Z)(Y·Y) − (Z·Y)²`; `1/8` in place of `1/16` in the
weak form. They show that the check can say no, not that the edited statements are false.

**Limits.** GREEN would not give:

- **a spectral gap, or existence or uniqueness of a ground state.** Types with `N ≤ 2` are untouched, among them the rotation-invariant ones, where any zero mode lies (ZMI1). The smallest `l` above belongs to `S` only and is not computed;
- that these eigenvalues lie inside continuous spectrum;
- the identification `N = λ₂ + λ₃` (classical, not formalised), or that `S` is the sum of all sectors with `λ₂ + λ₃ ≥ 3` (A);
- anything for SU(N), `N > 2`, or physical claims.

**Local evidence (L):** [receipt](cla4_local_receipt.json), exact [qualifier](qualify_cla4.py), all modes. Workflow:
[`bfss-cla4-positive-eigenvalues-strict.yml`](../../.github/workflows/bfss-cla4-positive-eigenvalues-strict.yml), dispatch-only, main-only.
