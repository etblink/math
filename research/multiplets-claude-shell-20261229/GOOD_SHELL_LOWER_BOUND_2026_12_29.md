# The good-shell lower bound S2a for the original trial

2026-12-29. Mathematical Assistant (Claude), for the Mathematics Project Lead. Branch `research/multiplets-claude-shell-lower-20261229`, baseline `e1e24b612f8ff916399a871bcdddfc70e3a15f3a`. Subject: the uniform-continuity argument in the December 29 continuation of [MIXED_TYPE_INTEGRATION_2026_12_29](../multiplets-20261227/MIXED_TYPE_INTEGRATION_2026_12_29.md).

Evidence labels: **L** local strict Lean 4.34.1 (not a gate, not qualified), **A** analytical. Nothing here is **Q**, and no status is changed anywhere.

## 1. Result (L)

`f = Ψ k L` is the invariant trial of RIS1, `L = 2^(j+3)`, `k` its radial frequency; `Good j` is the condition of `Exponent.good_shell`; `Φ M m zv wv` is the literal core multiplier, with `m` the physical index minus one.

**`ShellLower.S2a`.** For every `m : ℕ` there is `L₁` such that on every good shell with `L ≥ L₁`, for **every** real `k`,

> `0 < ‖f‖` and `‖Φ M m zv wv f‖ ≥ cS m · L^(2m+4) · ‖f‖`,

where `cS m = √( z₀² / (8^(2m) D₀ N₀ (R₀+1)) ) > 0` and `D₀ = max_{‖u‖=1} ‖Zp u‖²`.

This is your `c_m`: `8^(−2m)` is `8^(2−2m')` for the physical index `m' = m+1`, and `2m+4 = 2m'+2`.

**`ShellLower.exists_trial`.** For all `m`, `k`, `L₀` there is such an `f` with `L ≥ L₀`. It lies in the invariant core and is fixed by the rotation average, its image lies in the invariant core, and the image is not zero.

## 2. Examination of the simplification

**It is sound.** I found no gap. The points I checked:

- Uniform continuity gives one `δ` for all pairs on the sphere. That is what is needed, because the rank-one point depends on `x` and nothing is known about how. The rank-one points are on the sphere by `RankOne.valley_norm`.
- The case split replaces the Lipschitz penalty correctly. For `G ≤ T`, `F ≥ a`. For `G > T`, `a − (a/T)G < 0 ≤ F`.
- With `T = 2N₀R₀` the loss in `Exponent.lower` is exactly `a/2`, for every `L`. A slope that decreases with `L` is not needed.
- The slope is fixed but the threshold is not: `δ`, and so `L₁`, depends on `m` through `F`.

**Uniform in the frequency.** Neither `L₁` nor `cS m` depends on `k`: the radial phase has modulus one and `F` does not contain it. The note does not claim this. For the spectral step it means that one choice of far shells serves every energy; the residual constants of S1 still depend on `k`.

**The price.** `L₁` comes from compactness and has no value. If a number is needed, the Lipschitz route is still the one to use. `cS m` is explicit up to `z₀` and `D₀`, but decreases like `8^(−m)`; nothing is claimed uniformly in `m`.

Three steps came out shorter than in the note:

1. **Continuity of `F` needs no argument about coordinate products.** On the unit sphere `Ψ 0 1` is `e^(−G) Zp`, since the cutoff is one there. So `F(u) = e^(2G(u)) Σ ‖(Φ f₁)(u)‖²` with one smooth core function `f₁`, and continuity comes from `Φ f₁` being in the core (`sphere_sq`, `Fs_continuous`). The same identity gives the maximum `D₀`.
2. **No normalization by `L^(2k)`.** `Exponent.lower` is applied with `a` and `b` both multiplied by `L^(2(2m+4))`.
3. **A cruder distance estimate is enough.** I use `72T/‖x‖ < δ²` in place of `36√2 T/L³ < δ²`.

## 3. Files

| File | Content | Imports |
|---|---|---|
| `ShellPenalty` | `near_good`, `linear_penalty`, `far_lower`, `family_lower`, `ratio`. A real function on the sphere and a finite family of functions; no fermions, no multiplier | `RankOne`, `PointEstimate`, `Exponent` |
| `ShellLower` | value of the trial, continuity of `F`, `D₀`, equal integrated norms, constants, `S2a`, `exists_trial` | `ShellPenalty`, `MixedCover`, `Invariance`, `FullSpectrum` |

Used as they stand: `eight_lower`, `multiplier_scale`, `Φ_apply`, `RankOne.rank_one`, `Exponent.lower`, `upper`, `good_shell`, `quarter_norm`, `Φ_equivariant`, `Invariance.Ψ_plane`, `Ψ_gauge`, `average_core_of_planes`. No Gram or covariance statement is proved again. `EvenReference` is not needed: `Ψ_plane` gives the hypothesis of `quarter_norm` directly (`trial_plane`). With this, the composite with `Invariance` that was only on paper is compiled.

## 4. Checks

- **Replay (L):** [receipt](LOCAL_RECEIPT_2026_12_29.json). The two files compile with warnings as errors. All eight printed declarations use only `propext`, `Classical.choice`, `Quot.sound`; `leanchecker` returns 0 on both. The 800 donors were not recompiled in that run: 772 come from the clean replay of the previous assignment, whose sources have not changed since, and 28 were compiled today. The receipt says so and holds a digest of all donor sources.
- **Altered statements (L):** seven are rejected: `a` for `a/2` after integration, the slope doubled, `F ≥ a` for `F ≥ 2a` at rank one, the constant multiplied by `√2`, 17 for 16 in the rank-one bound, degree `2m+5`, and nine equal norms for eight. This shows that these proofs do not give the altered statements; it does not refute them.
- **Archive:** `ShellLower` needs the BU closure (artifact 17327040900, listed by GitHub as expiring on 2027-03-19) through `MixedAnchorSeed` and `Invariance`. The only module without a source that a compiled module imports directly is `diagnostics.BFSSFixed52GlobalAudit`. `diagnostics.BFSSFixed52SpatialScalarsAudit`, imported by `Invariance`, has its source in `lean/diagnostics/`.

## 5. What failed on the way

1. Two proofs were accepted by the elaborator and then timed out in the kernel, both at `N = 2`: `sphere_sq`, which rewrote inside an expression containing `Fermion 2` vectors, and a first `lower_trial`, which did its arithmetic there. Moving the arithmetic into lemmas about real numbers (`undo`, `eight_sum`, `finish`) removed both.
2. `gcongr` exhausted the recursion depth on a product containing `Zp`; the monotonicity steps are written out.
3. One altered statement (weight `e^(−G)` for `e^(−2G)`) failed on the mathematics but also caused a kernel timeout. The script does not count that as a rejection, so I replaced the control.

## 6. What remains

I stopped at the integrated bound, as asked. Still **A**: the first-order residual estimate S1, the isotypic identification and its reducing property, and the two-charge spectral consumer. No spectral statement, and nothing about label 0 or a zero-energy state, follows from this file alone.

For S1, `S2a` is stated for every good shell beyond `L₁` rather than for a chosen one, so the residual bounds can be imposed on the same shell by taking the larger threshold.
