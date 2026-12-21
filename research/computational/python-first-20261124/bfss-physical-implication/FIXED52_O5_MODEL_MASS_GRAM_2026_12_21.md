# O5 route (b): all seven native family Grams reproduced through the Spin(6)-singlet model and its vector highest-weight sector (2026-12-21)

Evidence level: **C** (floating-point validation against exact native data). This is not native Lean qualification and not an exact certificate. It does not change the A+C status of O5 ([record](FIXED52_O5_ALL_SEVEN_EXACT_DISCHARGE_AND_EXISTENCE_2026_12_21.md)). No physical claim is made.

Scripts: `local-exact/o5_singlet_reduction/` (`transverse_quartic.py`, `quartic_model.py`, `baryon_test.py`, `model_mass_gram.py`), with result files beside them. Prerequisites: [singlet reduction analysis](FIXED52_O5_SINGLET_REDUCTION_ANALYSIS_2026_12_20.md) §§8–9 (Howe model, binding of the seed by Spin(9) alone) and the [exact uniqueness certificate](FIXED52_SEED_EXACT_UNIQUENESS_2026_12_21.md).

## 1. What was missing

The §9 Gram reproduction (`gram_fock.py`) still applied the transverse generators K_{a,j} (j = 3..8) on the full adapted Fock space. These generators leave the Spin(6)-singlet sector only in pairs. The H3 core needs them only through the Spin(6)-invariant combinations

- Q_bc = Σ_{t≥3} K_{b t} K_{c t}, and
- R_{a,b j,c} = Σ_{t≥3} K_{a t} [K_{b j}, K_{c t}] (from reordering the (i, k) transverse pattern).

The ordered H3 tensor confirms this structure at 001 and 135. Every term with transverse indices has exactly one transverse pair, with equal indices, and its coefficient does not depend on the value t (`model_mass_gram.py` checks this per group).

## 2. Model operators

`transverse_quartic.py` normal-orders Q_bc exactly in the adapted modes (flavor A = 0..3, color/position ℓ = 0..5). It finds five parts:

1. **Baryon creation.** f†⁴ terms with four distinct flavors, i.e. ε^{ABCD} f†_{Aℓ1} f†_{Bℓ2} f†_{Cℓ3} f†_{Dℓ4} with a coefficient tensor C(ℓ).
2. **Baryon annihilation.** The adjoint f⁴ terms.
3. **Mixed part.** Flavor-contracted f†f†ff terms, which reduce on the singlet sector to quadratic u(6) words E E.
4. **Bilinear part.** A flavor-diagonal f†f term, i.e. a u(6) element.
5. **Constant.** 192 δ_bc.

`quartic_model.py` turns each part into an operator on the Howe model ⊕_k Sym⁴(Λᵏℂ⁶):

- **Baryon creation.** The validated slot-assignment map B†(T) Φ′(x₁⋯x₄) = 24 · Φ′(Σ_L T_L Π_j (ℓ_j ∧ x_j)) (`baryon_test.py`; κ = 24 for k = 0..5).
- **Baryon annihilation.** The adjoint of creation, taken in the α! metric of the model.
- **Mixed and bilinear parts.** Words in the adapted su(6) matrices.

The script checks three internal consistency properties: symmetry of the creation tensor, SU(4) consistency of the mixed coefficients, and flavor-diagonality of the bilinear part. All three hold to ≤ 4·10⁻¹⁵.

**Validation against Fock, on the bound seed.**

| Q_bc | relative residual | constant |
|---|---|---|
| Q00 | 3.5·10⁻¹⁶ | 192 |
| Q01 | 5.7·10⁻¹⁶ | 0 |
| Q11 | 1.9·10⁻¹⁶ | 192 |
| Q12 | 3.0·10⁻¹⁶ | 0 |

## 3. Mass core Gram in the model

`model_mass_gram.py` computes all mass cores (S_p, Φ_p, H3_p) of the native mass checker. It uses only:

- the bound singlet (`bind_seed_result.json`, 16 coefficients);
- su(6) matrices for the diagonal-block K_{a,i} (i < 3);
- the model Q_bc and R operators.

It then compares the 144 Gram entries, including the 1/330 normalization, the √2 escalation factors and the 1/8072064 seed norm, with the exact native values in `../o5_mass_native_check/out_<fixture>.json`.

The native checker uses Re⟨core, core′⟩ and asserts that it is exactly 0 whenever the total escalation e is odd; those 70 of the 144 entries are 0 by definition. The model computes them and checks that the real part vanishes, relative to ‖core‖·‖core′‖. (Correction, same day: the first version of `model_mass_gram.py` set the odd-e entries to 0 without computing them, so its "max where native = 0" was vacuous for those entries.)

| fixture | entries (odd e) | max relative error, even e | max \|model\| where native = 0, even e | max \|Re⟨·,·⟩\| / norms, odd e |
|---|---|---|---|---|
| 001 | 144 (70) | 5.0·10⁻¹⁵ | 0 | 0 |
| 135 | 144 (70) | 6.2·10⁻¹⁵ | 0 | 1.6·10⁻¹⁵ |
| 234 | 144 (70) | 1.2·10⁻¹⁴ | 0 | 2.6·10⁻¹⁵ |

Run times: about 60 s, 80 s and under 1 s (operators cached).

The model is the Cartan component of ⊕_k Sym⁴(Λᵏℂ⁶), with dimension 1 + 126 + 1,764 + 4,116 + 1,764 + 126 + 1 = 7,898 (hook-content formula). It is carried in the ambient spanning space of dimension 15,229 (the `ambient_Sym4_Lambda_k_spanning_dimension` field). The native computation runs on the full fermionic Fock carrier of 24 adapted modes (dimension 2^24). The relevant invariant subspace has dimension 16.

## 3a. The y family in the model

`model_y_pairs.py` computes Re⟨core_A, Z core_B⟩ from the same model cores, with Z = Σ_a d_a K_{a,a}. It assembles them into the 256 section pairs with the 52 Lean rows, exactly as `o5_y_native_check.py` does. It then compares them with the exact native pair values (`out_y_<fixture>.json`). The pair sums cancel, so each error is measured against the sum of the absolute values of that pair's terms.

| fixture | native nonzero pairs | max error / term scale | odd-e: max \|Re\| / norms |
|---|---|---|---|
| 001 | 128 | 4.0·10⁻¹⁵ | 0 |
| 135 | 128 | 2.2·10⁻¹⁵ | 1.8·10⁻¹⁵ |
| 234 | 128 | 2.3·10⁻¹⁵ | 2.6·10⁻¹⁵ |

The other 128 pairs vanish by parity: every term has odd e, and those terms are covered by the odd-e check.

## 3b. τ, ν, β, v and t in the model

**Which operators appear.**
- **Jets.** For a direction e_(i0,a0) with i0 < 3, the first-order jets of `o5_tau_native_check.py` insert one K_{a0,i0}, an su(6) element.
- **H3 tensor.** The derivative of the ordered H3 tensor along such a direction keeps transverse indices in equal pairs, with coefficients independent of the transverse value (asserted per group). So it uses the same model Q_bc and R operators.
- **v, t, β operators.** CV, B2_e (e in the diagonal block) are Majorana bilinears built from γ-matrices of the first three space directions. The converter asserts that each is pair-free and flavour-diagonal: a u(6) element plus a constant. The constant of 4·CV is 192·d₀d₁d₂ at 135 and 234; the B2 constants vanish.

**Where each family needs only these operators.**
- **ν** needs only directions (k, j) with x_kk ≠ 0, so it is entirely in the singlet model at every diagonal fixture.
- **v and t** are entirely in the singlet model at every diagonal fixture.
- **τ and β** need the transverse directions (3, a) at generic fixtures. At 001 the native direction classes (SO(8)×SO(2) stabilizer) avoid them.

Results are below. Errors are measured against Cauchy–Schwarz scales, Σ|c c′ m m′|·√(R_AA R_BB). An entry that vanishes exactly carries float noise of about 10⁻²⁰, so a scale built from the terms themselves is meaningless there; a first run that used that scale flagged false failures.

| family | fixtures | reference | max error / scale |
|---|---|---|---|
| τ | 001 | exact native (`fit_runs/tau_001.json`) | 3.7·10⁻¹⁵ |
| β | 001 | exact native (`fit_runs/betaF_001.json`) | 8.1·10⁻¹⁶ |
| ν | 001, 135, 234 | frozen records, as natively | 3.4·10⁻¹⁵ |
| v | 135, 234 | frozen records and native `out_vt` | 2.0·10⁻¹⁵ |
| t (full matrix) | 135, 234 | frozen records | 4.3·10⁻¹⁶ |

- v and t vanish identically at 001, which tests nothing.
- The class-symmetry checks (τ, ν, β at 001) hold to ≤ 6.5·10⁻¹⁶.
- At odd parity, real parts vanish to ≤ 3.8·10⁻¹⁵.

**Structure of the transverse generators (exact up to rounding, all 18).**
- The creation part of each K_{a,t} (t ≥ 3) has rank 1: an antisymmetric 4×4 flavor tensor M^t (Λ²ℂ⁴, the Spin(6) vector) times a symmetric 6×6 colour tensor N^a.
- The highest-weight combination K_w therefore creates only into flavors (0, 1) and annihilates only from flavors (2, 3). It maps singlet level m into the single flavor pattern (m+1, m+1, m, m), which carries S_(4^m,2)(ℂ⁶), with dimensions 21, 1,134, 7,056, 7,056, 1,134, 21 (total 16,422).
- By Schur's lemma, the transverse class weight 6 used natively equals 6× the contribution of K_w.

## 3c. τ and β at generic fixtures through the Spin(6)-vector sector

`model_vector_tau_beta.py` adds the transverse directions e_(t,a0), t ≥ 3, to the diagonal-block directions of `model_tau_nu.py`.

**Reduction to one complex direction.** Every jet is linear in the direction, and the cores before the insertion are Spin(6) singlets. By Schur's lemma, the native transverse class (weight 6 times direction 3) equals 6 times the contribution of the unit complex direction u = (e₃ + i e₄)/√2:
- for τ, Re⟨d₃V, d₃V′⟩ = Re⟨d_uV, d_uV′⟩;
- for β, Re⟨V, B2₃ d₃V′⟩ = Re⟨V, B2_ū d_uV′⟩.

**The highest-weight generator.** K_{a,u} = (K_{a,3} + i K_{a,4})/√2, the same combination for all three colours. It creates only into flavours (0, 1) and annihilates only from (2, 3), so every d_u core lies in the single flavour pattern (m+1, m+1, m, m) (asserted). That pattern carries S_(4^m,2)(ℂ⁶).

**Hybrid computation.**
- Everything before the insertion is a model state.
- K_{a,u} acts in the adapted Fock simulator on Φ′(model state). A vectorized Φ′ is self-tested against `fock_sim.phi`.
- Operators after the insertion act only on highest-weight states: Z, D, the transverse pairs and B2_ū. These states have at most about 193,000 entries.

**Derivative of the H3 tensor along x_(3,a0), decomposed and asserted.**
- Terms with one transverse index, equal to 3 (in slot i, j or k), with diagonal partners. The coefficient is carried by K_{·,u}.
- Terms of the form α n_i δ_jk + β n_j δ_ik + γ n_k δ_ij over transverse indices. The entries (3,t,t), (t,3,t) and (t,t,3) do not depend on t = 4..8, and (3,3,3) = α + β + γ.
- The coefficients along x_(4,a0) are the same, with index 3 replaced by 4.

The α, β and γ terms become K_{a,u} Q_bc, Σ_t K_{a,t} K_{b,u} K_{c,t} and Q_ab K_{c,u}.

**Results** against the exact native values (`o5_exact_modular/fit_runs/tau_<fx>.json` and `betaF_<fx>.json`; these exist only at fit fixtures):

| fixture | family | max error / scale | max \|transverse part\| / \|native\| |
|---|---|---|---|
| 123 | τ | 2.3·10⁻¹⁵ | 1.3 |
| 123 | β | 3.0·10⁻¹⁶ | 982 |
| 134 | τ | 1.9·10⁻¹⁵ | 1.3 |
| 122 | τ | 2.1·10⁻¹⁵ | 2.8 |
| 122 | β | 4.1·10⁻¹⁶ | 1.9 |

- There is no exact β at 134.
- All 128 native-nonzero pairs are checked at each fixture.
- At odd parity, real parts vanish to ≤ 1.3·10⁻¹⁵.
- The transverse part is not a small correction: at 123 it cancels against the diagonal part by up to a factor of about 10³ in β.
- **Negative control** (`O5_CTRL=drop_triple` at 123: omit the α, β, γ terms of dT). The errors rise to 1.1·10⁻³ (τ) and 4.8·10⁻³ (β) of scale. That is about twelve orders of magnitude above the real run, so it is detected.
- **Regression.** The refactored `model_tau_nu.py` reproduces its 001 results exactly.
- **Run time.** About 330 s per fixture.

**Remaining Fock dependence.** The highest-weight states are still handled in the adapted Fock simulator. They are not yet expressed in a symmetric Howe-type model of S_(4^m,2). That is the remaining step toward a fully representation-theoretic reduction of the vector sector.

## 4. What this establishes, and what it does not

**Established (C).** The mass family of O5 is computed exactly by a finite Spin(6)-singlet model built from three ingredients:

- one seed vector, fixed up to scale by Spin(9) invariance (exact certificate);
- su(6) words;
- baryon maps with κ = 24.

This model reproduces the native Gram to rounding at three fixtures, including two generic ones (135, 234). This is the representation-theoretic reduction the owner asked for, in the mass sector.

**Not established.**

- No exact (modular) version of the model computation exists yet.
- τ and β at generic fixtures go through the Spin(6)-vector highest-weight sector (§3c), which is still simulated in Fock coordinates rather than in a symmetric model of S_(4^m,2).
- There is no Lean statement.

## 5. Negative knowledge and pitfalls

- Normal-ordering in floating point leaves cancellation noise of about 10⁻¹⁵ in f†⁴ monomials that cancel exactly. This noise fails the distinct-flavor structure check. Prune relative to the largest coefficient (10⁻⁹) before the model extraction.
- The weighted adjoint of a map from sector k to sector k+1 is W_k⁻¹ M^H W_{k+1}. Swapping the arguments raises a dimension error, not a silent wrong result.
- A Gram comparison must compute every entry, including those that are zero by definition (odd e), rather than copying the zero.
- "Dimension" fields must distinguish the ambient Sym⁴ spanning space (15,229) from the Cartan model (7,898) and the invariant subspace (16).

## 6. Next

1. Make the model computation exact over F_p, reusing the moduli and CRT bounds of `o5_exact_modular`. Then compare with the exact mass certificates at all 13 fit fixtures. This gives an independent exact route for mass.
2. Replace the Fock simulation of the highest-weight vector states by a symmetric model of S_(4^m,2)(ℂ⁶) (Sym²(Λ^{m+1}) ⊗ Sym²(Λ^m) with highest-weight constraints), analogous to Φ′ for the singlets.
3. Scope Lean. The model's ingredients are finite-dimensional linear algebra, a much smaller target than the 2^24-dimensional Fock carrier. The seed statement would be "seed = ι(s)", where s is the unique singlet.
