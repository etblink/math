# The frozen seed is the unique Spin(9) × SU(2) fermionic singlet: exact certificate (2026-12-21)

**Theorem (C + A).** On the 2²⁴-dimensional FIXED52 fermion Fock space (native carrier), the subspace fixed by Spin(9) × SU(2) has dimension exactly 1. The nonzero frozen seed `originalFixed52Seed` spans it. Hence the seed is determined by its invariances up to one complex scalar, which its native-vacuum coefficient −84 fixes.

This agrees with Hynek–Trzetrzelewski, arXiv:1004.3397 (uniqueness of the coordinate-independent singlet), with the construction of Hoppe–Lundholm–Trzetrzelewski, arXiv:0809.5270, and with the degree-zero seed of Michel–Scheinpflug–Yin, arXiv:2611.09837 §III.2. The certificate here is independent of those proofs.

## Lower bound: dimension at least 1 (C, exact integers)

`seed_invariance.py`: the frozen seed, with 19,136 integer records (blob `91c57e1f`), is annihilated exactly by all 36 so(9) generators Σ_c θᶜ(γᵢγⱼ)θᶜ and all 3 color generators. The groups are connected, so it is invariant. The same invariances are also qualified (Q): `originalSeed_actualGauge_fixed` and `original_fixed52_planeUnitary_fixed`, where the star planes generate so(9).

## Upper bound: dimension at most 1 (C, exact over F_p; A for two standard facts)

`exact_uniqueness_certificate.py` → `exact_uniqueness_certificate_result.json`.

**Base field.** All matrices have entries in ℤ[i, √2, ½]. The ring map to F_p, with p = 2,147,483,497 ≡ 1 (mod 8), sends i ↦ 1,731,803,418 and √2 ↦ 974,023,842; both are verified. Rank over F_p is at most rank over ℚ(i, √2), so an F_p-nullity bounds the true dimension from above.

**Exact adapted modes.** u_P = c_P g_P, where g_P are Gaussian-integer vectors (2√2·v and √2·e_m). The following are checked exactly in integers:
- J g = i g;
- Hermitian orthogonality ⟨g_P, g_Q⟩ = 8δ or 16δ;
- bilinear isotropy g_Pᵀ g_Q = 0.

Every generator then has an exactly flavor-diagonal form h ⊗ 1₄ with no pair terms, checked mod p.

**Howe model (A, standard).**
- **Equivariance.** Φ′ (full symmetrizer) is u(6)-equivariant.
- **Injectivity.** Φ′ is nonzero, hence injective by Schur, on each Cartan component of Sym⁴(Λᵏℂ⁶).
- **Dimensions.** The dimensions match the Spin(6)-singlet sector: skew Howe duality, together with our exact sector count 1, 126, 1764, 4116, 1764, 126, 1. So Φ′ is a bijection onto it.
- **Selecting the Cartan component.** It is ker(C₂ − c(4ᵏ)), because the gl₆ Casimir strictly separates it among the components of Sym⁴(Λᵏ).

**Unknowns and conditions.** The unknowns are weight-zero monomials of Sym⁴(Λᵏℂ⁶), k = 0…6. The conditions are the 3 Spin(3) generators, the 3 color generators, C₂ − c(4ᵏ), and the single Spin(9)-mixing generator G₀₃ (spatial plane 0,3), evaluated as G₀₃∘Φ′ in Fock coordinates. Every Spin(9) × SO(3) invariant satisfies them.

**Results (F_p).**
- Model invariants per sector have dimensions (1, 1, 4, 4, 4, 1, 1), 16 candidates in total. This is the same as the character count.
- G₀₃ has rank **15** on the 16 candidates, so the final **nullity is 1**.

**Negative and consistency controls.**
- A Spin(3) generator (plane 0,1) and a Spin(6) generator (plane 5,7) in place of G₀₃: rank 0, nullity 16. They annihilate all candidates, as they must.
- A different mixing generator (plane 2,8): nullity 1 again.

## Scope

**Exactness.** The two bounds are exact computations, plus two standard facts (skew Howe duality for the dimension equality, and Casimir separation). Neither standard fact is compiled in Lean.

**Not compiled in Lean.** This is not a Lean proof. A native Lean version would need the Howe-model bijection, or a direct weight-space certificate (zero-weight blocks 1, 114, 2913, 8232, 2913, 114, 1).

**Use for route (b).** It supplies the seed-binding step: seed = c·S, with S constructible from symmetry alone.

**Relevance beyond BFSS.** The result is a purely relational characterization. The frozen numeric table (19,136 records) is fixed, up to one scalar, by its invariance relationships under Spin(9) × SU(2).

## Addendum (2026-12-21, evening): upper bound without Howe duality or Casimir separation (C, exact)

[Scoping record](FIXED52_SEED_UNIQUENESS_SCOPING_AND_CLOSURE_2026_12_21.md) §2.

The method is exact elimination over F_p of the annihilation equations on the native zero-weight space.
- The equations come from all ad(torus)-weight components of the 39 generators, on the 14,288 zero-weight adapted basis states.
- The elimination leaves one free coefficient, using equations totalling 30,895 nonzeros.

The result is dim ≤ 1 by rank lifting. The two standard facts listed under "Scope" above are no longer needed.
