# The transverse Gram identity at the anchor and at every rank-one point

2026-12-29. Mathematical Assistant (Claude), for the Mathematics Project Lead. Branch `research/multiplets-claude-anchor-gram-20261229`, baseline `ed0f426af266fe127d143058d879bbbb7322741f`. Subject: Section 4, and the rank-one formula of Section 5, of [FIRST_ORDER_AND_ANCHOR_NORM_2026_12_28](../multiplets-20261227/FIRST_ORDER_AND_ANCHOR_NORM_2026_12_28.md).

Evidence labels: **L** local strict Lean 4.34.1 (not a gate, not qualified), **A** analytical, **C** exact finite computation. Nothing here is **Q**, and no status is changed anywhere.

## 1. Results

`Zp`, `z₀ = ‖Zp(anchorRay)‖ > 0` are those of `AnchorLevels`; `Φx M m z w x` is the value of the literal multiplier `Φ` at the point `x` (`MixedTypeCore`); `up : Fin 8 → Fin 9` lists the axes 0,…,7. The index `m` of `Φ` is the `m − 1` of `A_m`.

| Statement | Declaration | Status |
|---|---|---|
| `⟪v_ij, v_kl⟫ = 16 z₀² (δ_ik δ_jl − δ_il δ_jk)` for all `i,j,k,l < 8`, with `v_ij = Σ_st Alt(γ⁸,γ^i,γ^j)_st θ⁰_s θ⁰_t Zp(anchorRay)` in the original `Fermion 2` | `MixedAnchorSeed.original_gram` | **L** |
| `‖Φx M m z w anchorRay Zp(anchorRay)‖² = 16 z₀² \|z₈\|^(2(2m+1)) (\|z'\|²\|w'\|² − \|⟨z',w'⟩\|²)`, any `z, w ∈ ℂ⁹`, transverse parts `z', w'` | `MixedAnchorSeed.original_norm` | **L** |
| the same is `32 z₀²` for `z = e₈+ie₇`, `w = e₆+ie₅`, every `m`; so the value is not zero | `original_norm_zw`, `original_nonzero` | **L** |
| at every point `n ⊗ q`, unit `n ∈ ℝ⁹`, `q ∈ ℝ³`: `16 z₀² \|z·n\|^(2(2m+1)) (\|Pz\|²\|Pw\|² − \|⟨Pz,Pw⟩\|²)`, `P` the projection orthogonal to `n` | `MixedTransport.rank_one_norm` | **L** |
| for the source polarizations: `16 z₀² ρ^(2m+1) (4 − 2ρ − 2σ)`, `ρ = n₈²+n₇²`, `σ = n₆²+n₅²` | `rank_one_norm_zw` | **L** |
| the same for the core operator: if `f(r n⊗q) = c Zp(n⊗q)` then `‖(Φ f)(r n⊗q)‖²` is `\|c\|² r^(4m+8)` times it | `core_norm` | **L** |
| sum over the eight polarizations of `cover` at every `n ⊗ q`: at least `32 z₀² / 8^(2m)` | `MixedCover.eight_lower` | **L** |

The first line with `i<j`, `k<l` is the identity of Section 4. The rank-one formula agrees with Section 5, including the exponent and the factor `4 − 2(ρ+σ)`. The last line divided by eight is `4·8^(−2m) z₀²`, which is `2a` with `a = 2·8^(2−2m) z₀²` in the indexing of the integration note.

**The first part needs no archive.** `MixedAnchor.transverse`, `gram` and `multiplier_norm` are proved on `Fermion 2` for every vector `s` killed by the eight original generators `planeK M i`, `i ≠ 8`, every polynomial of the anchor field on it, and the lowest eigenvalue `−16/√2`. Its import closure in this repository, 368 modules with itself, has all its sources in this checkout and contains no `diagnostics` module. The seed enters only in `MixedAnchorSeed`.

## 2. The smallest proof found of the transverse annihilation

The paper argument takes a transverse generator, notes that its orbital part vanishes at the point, and evaluates. In Lean neither the orbital part nor point evaluation is needed.

1. The seed `s₀` satisfies `planeK i s₀ = 0`, `i ≠ 8` (qualified donor `original_fixed52_unconditional_annihilation`), and `planeK i = ¼ Σ_a C_a(γ^iγ⁸)` over the three colours (`planeK_total`, from the donor `pairedPlaneK_eq_colorQuadratic`).
2. `[γ^iγ⁸, γ^jγ⁸] = −2 γ^iγ^j`, so the CAR commutator of two such generators gives `Σ_a C_a(γ^iγ^j) s₀ = 0` for `i ≠ j < 8` (`seed_transverse`).
3. `γ^iγ^j` commutes with `γ⁸`, so this generator commutes with the anchor field `Y = i√2 Σ_s ε_s θ¹_s θ²_s` (`field_commutes`). It therefore kills every polynomial of `Y` on `s₀`, in particular `Zp(anchorRay)` (`polynomial_kernel`).
4. On the lowest level `‖(iθ¹_s − ε_sθ²_s) Z‖²` sums to zero (`vacuum`), so `iθ¹_s Z = ε_s θ²_s Z`; the contributions of colours 1 and 2 cancel (`vacuum_pair`) and `C_0(γ^iγ^j) Z = 0` (`single_colour`).

The Gram matrix then follows as in Section 4: the action `C(A_ij) v_kl` is that of `so(8)` on bivectors, skew-adjointness gives orthogonality and equal norms (`GramHilbert.gram`), and the common norm is fixed by a trace. The paper changes to a basis of elementary skew matrices for the trace. In Lean one completeness identity does the same work:

`Σ_ij (P₊γ^iγ^j)_ab (P₊γ^iγ^j)_ef = 8(δ_ea δ_fb − δ_fa δ_eb)` on the plus eigenspace, `P₊ = ½(1+γ⁸)`,

which gives `Σ_ij ‖v_ij‖² = 896 ‖Z‖²` over ordered pairs, that is `448 ‖Z‖²` over `i<j`. It is checked by the Lean kernel on the integer table of the original matrices (`GammaFrame.frame_int`, 4096 cases, no `native_decide`) and carried to `pairedAlgebraData.gamma` by the donor `sourceGamma_entry`. It restates the completeness half of the certificate in `anchor_chiral_basis.py`, whose gamma reader I reuse unchanged.

## 3. Files

| File | Content |
|---|---|
| `GramAlgebra`, `GramHilbert` | CAR commutators; lowest vector; Gram matrix from the `so(8)` action; contraction. Any Hilbert space |
| `GramAnchor`, `GramPolar` | the structure `Anchor` (CAR, self-adjointness, Clifford matrices, completeness); Section 2 above; norm of `mixedP` |
| `GammaFrame` | the integer certificate and its transfer to the original matrices |
| `MixedAnchor` | `Anchor` for the original data; Gram identity and `Φx` norm on `Fermion 2`, seed facts as hypotheses |
| `MixedAnchorSeed` | the seed facts discharged; results for `Zp(anchorRay)` |
| `MixedTransport` | pointwise rotation law of `Φx`; transport by plane rotations and one gauge element; homogeneity; core operator |
| `MixedCover` | the eight-polarization bound |

No new covariance or highest-weight statement is proved. `plane_law`, `gauge_law`, `quarter` and `cover` are used as they stand in `multiplets-claude-20261228`. `axis_induction` and `colour` repeat the arguments of `Transport.same_axis` and `same_colour`, because those are stated only for norms of field polynomials.

## 4. Imports, and a correction to my previous report

**Correction.** On 2026-12-28 I wrote that four `diagnostics` modules are available only from the archived donor build, and the integration note repeats this. That is wrong. `SeedKBinding`, `ActualCoreBinding`, `BFSSFixed52HaarBridge` and `BFSSFixed52ExponentialAudit` have sources in this checkout, under `research/computational/python-first-20261124/bfss-physical-implication/local-exact/`; the qualifiers map the names.

The modules that are really missing are generated ones. Following sources from `MixedCover`, the search stops at exactly two:

- `diagnostics.BFSSFixed52GlobalAudit`, which provides `original_fixed52_unconditional_annihilation`. It is imported here and by `BFSSFixed52ExponentialAudit`, and is assembled by `assemble_fixed52_global.py` from generated shards;
- `diagnostics.Fixed52ExchangeChunks.GlobalConsumer`, imported by `Fixed52ExchangeChunks.NativeBinding`.

Behind them are 6,033 further modules without a source file in the checkout. All were taken, read only, from the BU closure artifact 17327040900 of run 50520343201 (SHA-256 `be88ab59…fccafc`, 6,182 file digests checked). **GitHub lists that artifact as expiring on 2027-03-19.** Without it the seed binding cannot be replayed except by regenerating the shards; `MixedAnchor` would be unaffected. Conversely, the archive is not closed under imports: some of its modules import modules that must be compiled from the checkout.

It follows that the composite with `EvenReference` and `Invariance`, which I could not compile last time, is now within reach locally. I did not attempt it here.

## 5. Checks

- **Lean replay (L):** [receipt](LOCAL_RECEIPT_2026_12_29.json), from `tools/replay_local.py` with an empty output directory. 763 donor modules compiled from this checkout on top of the 6,182 archived ones, then the nine candidate files with warnings as errors. All 33 printed declarations use only `propext`, `Classical.choice`, `Quot.sound`; stock `leanchecker` returns 0 on all nine.
- **Altered statements (L):** nine changed versions of the files are rejected, among them the constant 8, a plus sign in the Gram matrix, reversed `ε`, a missing complex conjugate, the factor without `σ`, and degree `4m+4`. This shows that the proofs do not prove the altered statements; it does not by itself refute them. These nine come from a second run on the same sources: in the first, one control had only timed out and another failed only on `calc` bookkeeping, so I replaced both.
- **Exact test of the constant (C):** `checks/small_fock_gram.py`, [output](checks/small_fock_gram_2026_12_29.json). One colour of 16 Majoranas acts on 256 dimensions. The 28 transverse generators built from the pinned source matrices have a common kernel of dimension one. On the vector `Z` that spans it, all 3,136 inner products equal the stated values with constant 16, and 20 random Gaussian-integer polarization pairs satisfy the contraction formula. This `Z` is not `Zp(anchorRay)`; it is an independent test of the generic theorem. Controls: the constant 8 is rejected, an unnormalized `Alt` gives a factor 36, and the identity fails on the Fock vacuum, which the generators do not annihilate.
- The `2²⁴`-dimensional vector was never constructed.

## 6. What failed on the way

1. Applying the generic theorems directly to `Fermion 2` timed out many times. The cause was not only the dimension: the real scalar action on `Fermion 2` comes from the product space, the generic one from restriction of scalars, and comparing the two unfolds `2^(8·3)`. Remedies: `polynomial_kernel` is stated for an arbitrary compatible real structure, eigenvalue equations use complex scalars, and `g`, `th`, `ε`, `S`, `planeK` are locally irreducible.
2. The first plan followed the paper: evaluate the rotation generator on a core function at the anchor. I dropped it when step 3 of Section 2 made it unnecessary.
3. A first proof of `vec_act` by rewriting all cases at once timed out; the commutators were factored out (`push`, `combine`, `bracket_triple`).
4. The transport could not reuse `Transport.Same`, which speaks only of `‖q(Y x) s₀‖`.
5. The first replay script took the archive to be closed under imports and read a comment beginning with "import" as an import line. Both are corrected.

## 7. What remains

- **Good shells (A).** `eight_lower` is the exact input at rank one. The passage to nearby points (the Lipschitz estimate), the integration with `Exponent.lower` and `upper`, and `‖u_L‖ ≥ c_m L^k ‖f_L‖` are still analytical. No constant there changes.
- **Isotypic sector and spectrum (A).** Untouched. No spectral statement is formalized here.
- **Qualification.** None requested. A gate for `MixedAnchorSeed` and what follows would need the BU closure; one for `MixedAnchor` would not.

Suggested next step: the lower bound on good shells, starting from `eight_lower` and `core_norm`, since both are already stated for the literal `Φ`.
