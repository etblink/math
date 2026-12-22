# Native Lean route for O5: feasibility analysis and the smallest consequential binding theorem (2026-12-21)

**Scope.** This is analysis (**A**) plus measured local kernel benchmarks (`local-exact/lean_kernel_budget/`).

**What does not change.**
- Qualification labels.
- BV and BW, which are not reopened.
- The A+C status of O5.

**What the objective needs.** The owner's objective (2026-12-21 14:52) is unconditional native Lean qualification of `fixed52_conditional_nonzero_kernel`. That means proving its seven premises (`hmass`, `hy`, `htau`, `hnu`, `ht`, `hb`, `hv`) in Lean for **every** configuration `x`, then composing with the qualified BW endpoint.

## 1. Layers of the native discharge

| layer | content | existing donors | risk |
|---|---|---|---|
| L1 operator binding | native `originalTrialK M a i` ↔ adapted modes: CAR, su(6)⊗1₄ action of the diagonal block, pair (Λ²ℂ⁴ ⊗ Sym²ℂ⁶) action of the transverse block, CV and B2 as u(6) + constant | `thetaMode`, `thetaMode_CAR`, `thetaMode_star`, `quantizeFrequency`, `thetaMode_commutator` (upstream OAI, FermionModes); integer γ (`SU2RealGammaProbe.gammaInt`) | low |
| L2 representation binding | Φ′ (products of adapted creators on the adapted vacuum Ω) intertwines: derivation rule for u(6); baryon and transverse-pair maps | L1 plus generic Fock algebra (induction on products) | low to medium |
| L3 seed binding | `originalFixed52Seed = λ · ι(s)` with s the 16-coefficient singlet | qualified invariances (`originalSeed_actualGauge_fixed`, `original_fixed52_planeUnitary_fixed`) | **high** |
| L4 all x → fixtures | covariance, polynomial class, full-rank design (the Dec 18 argument, so far **A**) | `original_fixed52_core_rotation_covariant`, `original_fixed52_gauge_equivariant`, `BFSSFixed52H3ColorTensor` covariance lemmas, `originalTrialCore_smul` | medium (standard, sizeable) |
| L5 fixture evaluation | the seven families' Grams at 13 fit fixtures | none in kernel | **high** (§2) |

## 2. Kernel budget (measured, Lean 4.34.1, `decide +kernel`, no `native_decide`)

| benchmark | size | time | per multiply-add |
|---|---|---|---|
| element-wise dot product, packed 64-bit words, linear decoding | 2,000 | 1.6 s | 0.8 ms |
| same | 8,000 | 17 s | 2.1 ms |
| divide-and-conquer decoding | 8,192 | 17 s | 2.1 ms |
| same | 32,768 | 247 s | 7.5 ms |
| one Kronecker product, one 1.3 MB hex literal per vector | 32,768 | 347 s | — |
| the **literals alone**, no theorem | — | 347 s | — |
| Kronecker product with literals in 8,192-bit chunks joined by a balanced tree | 32,768 | 113 s | — |

**Findings.**
1. Element-wise kernel arithmetic costs milliseconds per multiply-add and grows superlinearly.
2. Parsing a single large numeral is quadratic: 347 s for 2.6 Mbit with no proof at all. Chunking reduces this, but data ingestion still dominates.
3. Arithmetic on packed literals (one GMP product) is cheap. Dot products and vector sums can be amortized this way.
4. Sparse structured operators do not reduce to packed products in any way identified yet. These are derivations on Sym⁴(Λᵏℂ⁶), baryon maps and pair operators.

**Update (same night).** The [S3|S3 pilot](FIXED52_S3S3_KERNEL_PILOT_2026_12_21.md) measured structured certificates at about 0.13–0.9 ms per multiply-add. The toy benchmarks above measured literal decoding and are **not** a lower bound on kernel cost. One full mass entry at one fixture took about 25 kernel-minutes.

**Consequence for L5 (negative knowledge).** Evaluating one fixture of the current reduced model takes about 10⁸ exact multiply-adds over ℚ(i, √2). That is about 130 operator applications with about 6·10⁵ nonzeros each; the mass S-chain alone is about 10⁷. At the measured rates this is **days of kernel time per fixture**, times 13 fixtures, times the families, plus the vector sector (≈ 193k states) for τ and β.

The Spin(6) reduction is necessary but **not sufficient** for kernel evaluation. It was already measured infeasible on the native 2²⁴ carrier (Dec 20), and it remains so after the reduction by 2–3 orders of magnitude. A native discharge needs one of the following:
- (a) fixture certificates of at most about 10⁵–10⁶ element-wise operations each;
- (b) a verified packed representation of the structured operators;
- (c) closed-form, symbolic evaluation of the Gram entries from su(6) representation theory.

None of these exists yet.

## 3. The smallest consequential binding theorem

No single small theorem tests the whole approach. L1/L2, L3 and L5 fail or succeed independently. The smallest theorem that is **consequential** — every later identity depends on it, it binds the reduced representation to the very operators BW consumes, and it tests the proof style — is:

**Theorem B1 (adapted-mode binding), stated for `pairedAlgebraData`.**

Let g_P ∈ ℤ[i]^48, with P = (A, ℓ) ∈ Fin 4 × Fin 6, be the 24 unnormalized adapted mode vectors. The √2 of the normalized modes is absorbed, as in the exact uniqueness certificate. Let C_P := `thetaMode` g_P. Then:

1. **CAR.** C_P C_Q + C_Q C_P = 0, and C_P C_Q* + C_Q* C_P = n_P δ_PQ · 1, with n_P ∈ {8, 16}.
2. **Diagonal kind.** For (a, i) = (0, 0): [`originalTrialK` M 0 0, C_P] = Σ_Q H_QP C_Q. Here H is block-diagonal in the flavour A and the same for every A (su(6) ⊗ 1₄).
3. **Transverse kind.** For (a, i) = (0, 3): [`originalTrialK` M 0 3, C_P] = Σ_Q T_QP C_Q*, with T = M³ ⊗ N⁰ (Λ²ℂ⁴ ⊗ Sym²ℂ⁶, rank one; checked numerically today for all 18 transverse generators).

**Proof plan.**
- `originalTrialK` = `quantizeFrequency` K^(a,i). Here K is the real antisymmetric matrix 2(Γ − Γᵀ), whose colour slots always differ, and the θ anticommute off the diagonal.
- `thetaMode_commutator` reduces (2) and (3) to 48-dimensional vector identities iK g_P = Σ H_QP g_Q (respectively Σ T_QP ḡ_Q).
- (1) reduces through `thetaMode_CAR` and `thetaMode_star` to finite sums of 48 terms.
- All checks are over ℤ[i] with the integer γ-matrices, a few thousand element operations in total, well inside the kernel budget.

**Why it is consequential.** Every intertwining identity on the owner's list (item 4) follows from B1-type identities for the remaining generators by generic Fock algebra (induction on products of creators):
- the u(6) action on Φ′;
- the baryon maps in Q_bc;
- the highest-weight transverse insertion K_u;
- B2 and CV (u(6) plus a constant).

**What it does not test.** It does not test L3 or L5. Their go/no-go tests come next.

## 4. Go/no-go tests that should precede extensive formalization

1. **G-L5 (certificate size).**
   - In exact arithmetic (Python), measure the smallest fixture certificate the model admits: explicit core vectors plus the recursion checks, and Krylov or residual-symmetry compressions. Report element-operation counts.
   - Separately, try a kernel-checked structured-operator certificate (one su(6) derivation on Sym⁴(Λ¹ℂ⁶), M v = w) to measure its real cost.
   - If no certificate reaches about 10⁶ operations per fixture, pursue (c), a symbolic su(6) evaluation, before any L5 formalization.
2. **G-L3 (seed binding route).**
   - Direct evaluation of ι(s) on the native carrier needs an estimated 10⁹ native terms (thousands of model monomials × 24 permutations × up to 4,096 native components each): infeasible in the kernel.
   - Binding through uniqueness needs "dim of the Spin(9)×SU(2) invariants = 1" in Lean. That requires skew Howe completeness (the SU(4) first fundamental theorem on Λ(ℂ⁴⊗ℂ⁶)) or rank certificates on weight blocks of size up to about 8,000. Both are large.
   - A cheaper first consequential binding with the frozen table is ⟨Ω, `originalFixed52Seed`⟩ = λ₀ exactly, where Ω is the adapted vacuum. Ω is a product over 12 two-mode blocks with at most 4,096 native components, and the seed has 19,136 records. This fixes the normalization anchor (owner item 3) cheaply, but it does not by itself prove membership in ι(model).

## 5. The seed through symmetry (owner's foundational interest)

**Current status** ([certificate](FIXED52_SEED_EXACT_UNIQUENESS_2026_12_21.md)):
- The lower bound is exact: Q invariances plus an exact integer annihilation check.
- The upper bound is exact over F_p, with the explicit ring map ℤ[i, √2, ½] → F_p: an F_p rank of 15 forces rank ≥ 15 over ℚ(i, √2), so nullity ≤ 1.
- The upper bound still uses two standard facts on paper (A): Howe-model completeness of the Spin(6)-singlet sector, and Casimir separation of the Cartan component.

**Reusable statement, independent of FIXED52.** On the 2²⁴-dimensional Fock space of the 48 Majoranas of SU(2) BFSS, the Spin(9) × SU(2)-invariant subspace has dimension one. This agrees with Hynek–Trzetrzelewski 1004.3397.

**Recommended next step for this result.** Replace the two standard facts by a direct exact certificate. Compute exact F_p ranks of the Spin(9) × SU(2) generator systems on the zero-weight blocks of the native carrier, then lift through the same ring argument. This makes the characterization purely "exact computation plus a ring argument" (C), with no Howe duality. It is also the natural shape for a later Lean proof by rank certificate, subject to the kernel budget above.

## 6. RI-LEAN-07 reuse (owner's pointer, commit 9133be8)

I agree with the independent review: **preserve for reuse; do not reopen BV or BW.**
- The Gaussian moment-transfer identity and its conditional-reflection explanation (reflect the independent spherical column across the residual direction w; odd powers of Q = x·w cancel) are a clean reusable lemma family.
- They act on the Gaussian moment layer, which BV already settles for the actual consumers. They do not touch L3 or L5.
- The review's correlated-colour counterexample is important negative knowledge: E[Q] = ρ v² n(n−1) > 0. The transfer must not be applied to the FIXED52 pair precision K without a covariance-aware proof.

## 7. Decision and plan

1. **Formalize B1 next** (cheap, needed in every variant): CAR, one diagonal and one transverse generator, on `pairedAlgebraData`, local replay first. It becomes a candidate contract only after local replay and review.
2. In parallel, in exact arithmetic, **G-L5**: measure the smallest fixture certificates, and test whether symbolic su(6) evaluation is viable. This decides whether L5 is feasible in the kernel at all.
3. **Seed:** produce the direct weight-block exact upper bound (§5), removing the Howe and Casimir dependence. Then decide the L3 route.
4. **Not yet:** large formalization of L2–L5, the vector-sector symmetric model in Lean, and any CI dispatch. The symmetric S_(4^m,2) model (owner item 1) continues in Python as **C**, because it determines L5 certificate sizes.

**Evidence labels in this memo.**
- Benchmarks: local measurements.
- Layers and plans: A.
- No new C or Q results.
