# Seed uniqueness: route scoping; three notions of closure (2026-12-21, evening)

Owner request (17:41):
- scope seed uniqueness, comparing the Weyl-multiplicity and Howe-completeness routes, checking existing mathematics and Mathlib first, and preferring the smallest sufficient theorem;
- distinguish three notions of closure, briefly;
- then run one bounded S3|S3 kernel pilot.

Evidence labels used here:
- **C (exact)**: the new uniqueness certificate.
- **A**: the elementary lemmas and the route comparison.

No qualification change.

## 1. What exists

**Mathlib (pinned `d13f23b7`).**
- *Has:* Lie-algebra weights and root spaces, Cartan subalgebras, Killing forms, root systems, sl₂ triples and primitive vectors (`Algebra/Lie/Sl2`), finite-group characters and invariants (`RepresentationTheory/Character`, `Invariants`), and exterior and Clifford algebras.
- *Lacks:* any Weyl character or multiplicity formula, Casimir theory, Howe duality, and the first fundamental theorem of invariant theory.

**Upstream OAI and our qualified chain.**
- `quantizeFrequency_ground_exists` and `quantizeFrequency_ground_killed` give a ground vector annihilated by all negative-frequency modes. For the J-type frequency matrix this is the adapted vacuum Ω.
- `AlgebraData.theta_irreducible` gives completeness of monomials on Ω.
- `originalSeed_actualGauge_fixed` and `original_fixed52_planeUnitary_fixed` (Q) give invariance of the seed.
- B1 (L) gives the adapted modes, CAR, and the generator commutators.

## 2. A third route, and it is the smallest

Only the **upper bound** dim ≤ 1 needs proof; the lower bound is the qualified invariance of the nonzero seed. The upper bound needs only the *easy* direction of representation theory:

1. An invariant vector v is annihilated by the Lie algebra so(9) ⊕ so(3) (differentiate the one-parameter subgroups).
2. Hence H v = 0 for the rank-5 torus (planes 01, 34, 56, 78 and colour 0).
3. Hence X_α v = 0 for every ad(torus)-weight component X_α of every generator X, since X_α is a polynomial in ad(H) applied to X.

These are linear equations on the coefficients of v in the adapted Fock basis.

**New exact result (C).** `o5_singlet_reduction/uniqueness_exact_fp.py`, with result in `uniqueness_exact_fp_result.json`:
- The zero-weight space has **14,288** basis states, and the equations from all 118 nonzero-weight components number 1,020,672, with 3,239,040 nonzeros.
- Exact elimination over F_p (p = 2,147,483,497, with the ring map ℤ[i, √2, ½] → F_p of the earlier certificate) uses union-find with ratios mod p, which is a genuine F_p computation.
- It leaves **one free coefficient** after 14,287 elimination steps. **The used equations total only 30,895 nonzeros.**
- So rank over F_p ≥ 14,287. Since rank over ℚ(i, √2) ≥ rank over F_p, the complex solution space has dimension ≤ 1.

With the qualified invariance of the nonzero seed: **the Spin(9) × SU(2)-invariant subspace is exactly the line of the seed.** The proof uses neither Howe duality nor Casimir separation; it supersedes the A-dependence of the earlier certificate.

**Negative knowledge.**
- Strict triangular peeling in raw unknowns, which would need no ratios, reaches only 920 of 14,288 from the best root tested. Ratio-carrying elimination is necessary.
- A floating-point version of the same elimination agrees with the exact result (`uniqueness_propagation.py`).

## 3. Route comparison

| route | new theory in Lean | finite computation in the kernel | verdict |
|---|---|---|---|
| **Weyl / Kostant multiplicity** | Weyl character or multiplicity formula and complete reducibility for Spin(9) × SU(2): none in Mathlib; very large | cheap with Kronecker packing (24-binomial product, 768 coefficient extractions) | largest theory cost |
| **Howe completeness** | first fundamental theorem for SL₄ on Λ(ℂ⁴⊗ℂ⁶) (Spin(6)-singlets = Φ′(model)), plus Cartan-component selection: none in Mathlib; large | tiny (16 candidates, rank 15) | large theory cost |
| **Direct elimination (new)** | elementary: invariance ⇒ Lie-algebra annihilation; weight components; rank lifting under a ring map. Plus a **generic, reusable adapted-Fock-basis library**: monomials on Ω, orthogonality from CAR, completeness from `theta_irreducible`, coefficient extraction | the 14,287 used equations (≈ 3·10⁴ F_p operations) and the generator components on basis states (B1 template, 39 generators) | **smallest sufficient theorem** |

**Recommendation.** Formalize the direct route. Its theory is elementary and reusable; the same adapted-Fock-basis library is needed for the seed binding of route (b). Its certificate is small.

**Remaining Lean design points:**
- the rank-lifting lemma (an explicit nonzero (n−1)-minor mod p, or a direct "solution with zero root coefficient is zero" induction carried out mod p and transported);
- emitting the 39 generator components as B1-style identities.

**Relevance beyond FIXED52.** The characterization "the seed is the unique Spin(9) × SU(2)-invariant line" now rests on exact computation and elementary linear algebra alone. It is a reusable relational characterization of the SU(2) BFSS fermionic singlet (cf. Hynek–Trzetrzelewski 1004.3397).

## 4. Three notions of closure (brief)

1. **Lie closure of the native operators.** The 27 K generate all of so(48), dimension 1,128 (`lie_closure_K_result.json`). This says the operator algebra acts irreducibly on each half-spin module. It **does not** by itself bound the expectation computation.
2. **Closure of the bounded-degree expressions FIXED52 requires.** These are finite: Z(x)ⁿ for n ≤ 12, the Φ₀ and H₀ words, and their jets. They are huge as Clifford elements, but they matter only through the vectors W s. For mass, adjointness collapses them to six moment sequences ⟨X, Zⁿ Y⟩ with X, Y ∈ {s, Φ₀, H₀}.
3. **Closure modulo identities that hold in expectation on the seed.** The expectation functional W ↦ ⟨s, W s⟩ vanishes on A𝔤 + 𝔤A (the seed is annihilated by the symmetry algebra on both sides). It is therefore determined on the quotient A/(A𝔤 + 𝔤A).
   - For the mass family, the image of the required words in this quotient is spanned, at most, by the **236 invariant coefficients** (exact, §2 of the [pilot memo](FIXED52_O5_ALGEBRAIC_EXPECTATION_PILOT_2026_12_21.md)).
   - The definitional identities (Φ₀ = (160 s − Z² − B) Z s, and similarly H₀) re-express blocks but introduce new irreducible expectations (Z^k B Z^l, …). No smaller generating set was found.
   - **The extreme case of notion 3 is complete.** Modulo the annihilation identities plus normalization, the seed itself is determined (§2: the invariant line is one-dimensional). So *every* expectation value is relationally determined.

**The distinction the owner asked to preserve, made precise by this case:**
- **Structural compression:** how many independent quantities suffice. Here: 236 coefficients, six sequences, one line.
- **Relational determination:** whether the relations fix the values. Here they do, completely: the uniqueness of the seed.
- **Computational accessibility:** what it costs to extract a value from the relations. Here it means elimination over 14,288 unknowns for the seed itself, and operator applications of about 3·10⁵ nonzeros each for Gram entries.

The so(48) result bears on (1) only. Notion (3) yields complete determination, but not cheap access.

## 5. Next

The bounded S3|S3 kernel pilot (separate record), under an explicit budget, without automatic extension to three fixtures.
