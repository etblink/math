# O5 mass: exact analytical-plus-computational discharge (2026-12-21)

**Classification: A+C (analysis plus exact computer-assisted evaluation). This is NOT a Lean qualification.** It does not change the status of the BW hypothesis `hmass` inside Lean. It establishes that the mathematical statement `hmass` with **N = 1** is true at `originalFixed52Seed`, by the evidence below.

**Statement.** For all 16 × 16 mass sections (l, r) and every real 3×9 X,

> rowPair Sn Un (originalTrialCore MPd originalFixed52Seed) l r X = 1 · massPoly l r X.

## Chain of the argument

1. **Polynomial class (A, Dec 18).** Covariance comes from the qualified donors (BK `originalSeedCore_actualGauge_forward`; AL/AJ plane covariance) together with the orbit reduction to a nonnegative diagonal D(x). It follows that the native rowPair(l,r), restricted to D(x), is a symmetric polynomial in gᵢ = xᵢ². That polynomial is homogeneous of weighted degree n = D/2 in (s, u, v), with D = d_l + d_r, and it is zero for odd D. [Memo](FIXED52_GLOBAL_POLYNOMIAL_UNIQUENESS_AND_SOURCE_BOUNDARY_2026_12_18.md) §§2–3.
2. **Frozen side in the same class (C, exact).** Every frozen mass record of reconstruction `aef623ab` has exponents with a + 2b + 3c = D/2, and every odd-D record is empty (`mass_uniqueness_assembly.py`).
3. **Exact native values at the 13 fit fixtures (C, exact; this memo).** At each of 123, 001, 012, 011, 111, 013, 112, 023, 113, 122, 134, 125 and 114, all 256 section pairs satisfy rowPair = massPoly exactly, with ratio 1.
4. **Full-rank designs (C, exact over ℚ).** For D = 2, 4, …, 16 the 13 × dim matrices of monomials sᵃuᵇvᶜ at the fit fixtures have full column rank (dimensions 1, 2, 3, 4, 5, 7, 8, 10). Ranks are recomputed by exact Fraction elimination and agree with the Dec 18 mod-prime minors.
5. **Conclusion.** The difference polynomial is in the class and vanishes at a full-rank design, so it is zero on every D(x). Covariance (step 1) then extends the identity to every X. ∎

## Exact evaluation (step 3)

The scripts are `local-exact/o5_exact_modular/modular.py`, `o5_mass_exact.py` and `mass_uniqueness_assembly.py`. Certificates are in `mass_exact_certificates/`.

**Construction.** The core construction and the comparison are those of `o5_mass_native_check.py`: rows parsed from the Lean source, the frozen reconstruction, the native K and seed, and `h3tensor.ordered`.

**Integrality.**
- Every native operator is a signed permutation of Fock basis states times 1 or i, and the seed is integral.
- d, 160s and the H3 tensor entries are integers (asserted).
- So every core vector is a Gaussian-integer vector.
- The √2 powers, 1/330 and 1/8,072,064 are applied exactly afterwards. Odd √2 powers are asserted to have zero real part.

**Rigorous bound (no floating point).** An integer β ≥ ‖v‖₂ is propagated through the identical construction:
- ‖θ‖ = 1 and ‖K_{a,i}‖ ≤ 16, by the triangle inequality over the 16 terms;
- ‖Σ c_j v_j‖ ≤ Σ |c_j| β_j;
- ‖seed‖ ≤ 2842, since 2842² ≥ 8,072,064.

Cauchy–Schwarz then bounds every |Re|, |Im| of every raw Gram entry by β_A β_B, which is at most 2¹⁵³.

**Modular arithmetic.**
- Primes are taken below 2³¹, chosen with ∏p > 2 · max β_A β_B + 2: 4 primes (124 bits) or 5 primes (155 bits).
- Primality is checked by deterministic Miller–Rabin.
- Residue products are < 2⁶², and every accumulation stays < 2⁶³.
- An entry is dropped only if it is ≡ 0 modulo all primes, which is exact since |entry| ≤ β < ∏p/2.
- CRT gives the symmetric representative, and |value| ≤ bound is re-asserted.

**Source identities (asserted by blob).**

| Input | Blob |
|---|---|
| Rows `BFSSFixed52LiteralFirstJet.lean` | `1fb46099600dae2423c837e13acb8faed322f947` |
| Reconstruction | `aef623abeed41d60c3c5ce1462c26a4582364964` |
| Seed | `91c57e1f3f1e856a51bbc11dbb5a01ee9099ecc0` |
| `h3tensor.py` | `6f025a08732310e7289b0b27f3060fb20940d882` |
| `ops.py` | `4eb2715d6f38e5d2f3f15fc516826202fd09ad36` |

Script blobs are recorded in each certificate.

**Normalization.** The native seed is the integer seed / √8,072,064 (`originalSeed_eq_scaled_frozen`). The operator transcription (Y = Z/√2, Φ = (1/√2)(160s − Z² − B)Z, H3 = (1/(2√2·330)) Σ T K K K) is that of the [native check memo](FIXED52_O5_MASS_NATIVE_CHECK_2026_12_19.md). That transcription is an analytical step (A); it has not been compiled.

| Fixture | equal / 256 | ratio | bound bits | modulus bits | s |
|---|---|---|---|---|---|
| 001 | 256 | 1 | 108 | 124 | 47 |
| 012 | 256 | 1 | 131 | 155 | 138 |
| 011 | 256 | 1 | 119 | 124 | 120 |
| 111 | 256 | 1 | 115 | 124 | 80 |
| 013 | 256 | 1 | 138 | 155 | 122 |
| 112 | 256 | 1 | 135 | 155 | 258 |
| 023 | 256 | 1 | 141 | 155 | 119 |
| 113 | 256 | 1 | 142 | 155 | 255 |
| 122 | 256 | 1 | 139 | 155 | 280 |
| 123 | 256 | 1 | 144 | 155 | 274 |
| 134 | 256 | 1 | 151 | 155 | 266 |
| 125 | 256 | 1 | 153 | 155 | 281 |
| 114 | 256 | 1 | 147 | 155 | 307 |

## Cross-validation and negative controls

- **Cross-validation.** The exact Grams at 001, 135 and 234 (the latter two are not fit points) are **string-identical**, all 144 entries each, to the independent Python-integer native outputs of `o5_mass_native_check.py`.
- **Row 1 sign flipped.** Detected at every fixture (242 of 256 equal).
- **1/330 dropped.** Detected at every fixture except 111. At 111 every H3 Gram entry is exactly 0 (the traceless cubic tensor vanishes at the isotropic point), which the assembly asserts.
- **Single-prime CRT.** Changes 42 to 43 of the 78 entries (25 at 111), so the full modulus is needed.
- **Seed perturbed** (one record +1, at 001). Only the 128 parity-zero pairs remain equal; every nonzero pair fails.

## Status and limits

- **Proved.** O5 mass is proved at level A+C with N = 1, the same normalization as the BT boundary.
- **Still open.** The other six identities (y, τ, ν, t, β, v) remain open, and the unconditional existence milestone needs all seven.
- **Assumptions.** The A steps (the covariance argument from the qualified donors, the orbit reduction, and the operator transcription) are not compiled in Lean. Native Lean qualification of O5 remains a separate, later milestone.
