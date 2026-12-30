# Triangle decomposition, pure-seed moments and parity identities

2026-12-30. Mathematical Assistant (Claude), for the Mathematics Project Lead. Answers [FIXED52_TRIANGLE_PACKED_MOMENTS](../zero-modes-20261223/FIXED52_TRIANGLE_PACKED_MOMENTS_2026_12_30.md), baseline `e1fadc38`.

Labels: **L** local strict Lean, **A** analytical, **C** exact finite computation, **H** estimate or expectation. Nothing here is qualified. **No zero mode is proved to exist.**

## Summary

1. All five items are proved in Lean (L). Your decomposition, signs, representatives and all six moment polynomials are correct as stated.
2. The sixth moment holds at every configuration. After measuring the cost I extended the method: the eighth, tenth and twelfth moments are proved too.
3. All mass and Yukawa records between the ten pure-seed sections follow, in the form of the O5 consumer, with `N = 1`.
4. The parity identities hold for all four families (mass, `τ`, `β`, Yukawa) and all 16 sections, `Φ` and `H₃` included. They need no certificate.
5. 636 of the consumer's 1,024 ordered premises in these four families are now proved with `N = 1`. 512 of them are parity zeros.

## Results (L)

`s = ‖x‖²`, `u = invariantU`, `v = detG`, `s₀` the literal seed.

| Item | Statement | Name |
|---|---|---|
| 1 | each of the 48 literal terms depends only on the bits of its own triangle, reordering signs included | `TriangleGauge.expo_affine`, `coef_out` |
| 1 | the two terms of an edge cancel on equal bits and give the same real sign on unequal ones | `local_terms`, `pair_sum` |
| 1 | **`K_x e_z = 2 Σ_j ℓ_x(z_j) e_(z with edge x of triangle j flipped)` for all `2²⁴` configurations** | **`field_column`** |
| 1 | on a sector the field is the tensor sum of `±[[0,c,b],[c,0,a],[b,a,0]]`; norms are preserved | `TensorTree.opL_den`, `TreeRecords.vec_norm'` |
| 2 | **the 226 sectors built from 18 tensors are the literal packed seed** | **`SeedCompare.seed_binding`** |
| 3 | `‖(aK₈₀ + bK₇₁ + cK₀₂)^p s₀‖² = 4^p Σ g² ‖H^p R‖² / 8072064`, integers `a, b, c`, every `p` | `PointPowers.moment` |
| 3 | sixth moment at `(1,0,0)`, `(0,1,1)`, `(1,1,1)`: `297640960/3003`, `4054368800/3003`, `5462178320/1001` | `sixth_points` |
| 3 | every moment `Re⟪Y^m s₀, Y^n s₀⟫` is zero for odd `m+n`, else a combination of `s^a u^b v^c` with `a+2b+3c = (m+n)/2` | `InvariantPowers.mom_odd`, `mom_even` |
| 3 | **`‖Y³s₀‖² = (297640960/3003)s³ + (278873520/1001)su + (24868000/91)v` for all `x`** | **`SixthMoment.sixth_moment`** |
| 4 | **your polynomials of degree 2 to 12, for all `x`** | **`HigherMoments.moments`** |
| 4 | 100 ordered mass and 100 ordered Yukawa pairs of pure sections, `N = 1` | `PureRecords.mass_pure`, `yukawa_pure`, `O5_mass_pure`, `O5_y_pure` |
| 5 | mass, `τ`, `β` vanish at every `x` for opposite degree parity, Yukawa for equal parity | `mass_parity`, `tau_parity`, `beta_parity`, `yukawa_parity` |
| 5 | the same as consumer premises, 128 ordered pairs per family | `ParityRecords.O5_*_zero` |

The 200 pure-section pairs are your 110 unordered records. They include the wrong-parity pairs, where the archive has no record.

## Review of the triangle note

- **One operator instead of sixteen.** With the right basis phases, all eight triangles and both occupations carry the same local operator: `ℓ_x(t) = 0` if the two bits of the edge agree, otherwise `(−1)^(third bit)`. One particle gives your `H`, two particles give `−H`, and `0` or `3` give zero. The sign per occupation is therefore not a separate table.
- **Direction of the gauge.** The `gauge_i_powers` in `compression.json` act on coefficients. On basis vectors the phases are the inverses. With the wrong direction, 128 of the 192 non-cancelling local exponents fail (C). The note does not say which is meant.
- **Reordering.** The number of inverted pairs (78 of 276) is a quadratic form over `F₂`. A hop changes it by an affine function. Adding the literal parity strings removes every coefficient outside the triangle. This replaces a check over masks by 48 × 24 coefficients.
- **Phases of the seed.** `phase_i_power` is zero in all 226 sectors and the global sign is `−1` in 49. Only the sign of the operator changes, so norms of powers do not see it (`nrm_not`).
- **Point sets.** The seven fit points suffice: the shape theorem fixes the monomials, and `HigherMoments` inverts each linear system exactly. Your two holdout points are not needed for a proof.

## Method, where it differs

- **Seed binding.** Both vectors have squared length 8072064, and their inner product, 19,136 lookups in the stored blocks, is 8072064. So the difference is zero. No mask range is enumerated.
- **Shape of the moments.** Infinitesimal invariance makes each moment constant along plane rotations. On a diagonal point it is a homogeneous polynomial. Averaging over signs and permutations, with Newton's recursion for power sums, gives the three scalars. This works in every degree and uses no computation.
- **Parity.** A `9 × 3` matrix has rank at most three. Hence some product of row rotations carries `x` to `−x`, and every row-invariant function is even (`row_parity`). A section of degree `d` satisfies `P(−x) = (−1)^d P(x)`. This needs neither the diagonal reduction nor colour rotations. For `β` one more fact is needed: the charge operators turn with the orthogonal spin matrix (`charge_cov`).

## Position of the O5 premises

Ordered pairs out of 256 per family, all with `N = 1`, unconditional:

| Family | Parity zeros | Other pairs | Proved | Open |
|---|---:|---:|---:|---:|
| mass | 128 | 52 | 180 | 76 |
| Yukawa | 128 | 48 | 176 | 80 |
| `τ` | 128 | 16 | 144 | 112 |
| `β` | 128 | 8 | 136 | 120 |

The `τ` and `β` pairs in the third column come from the previous branch. Eight more `β` pairs (left degree 5 or 7, right degree 1) follow from open mass pairs. All open mass and Yukawa pairs contain a section with `Φ` or `H₃` rows. The `ν`, `t` and `v` families are not treated.

## Cost

Two cores, 16 GB. Wall time and peak anonymous memory of one strict compile.

| File | Time | Memory | Content |
|---|---:|---:|---|
| `TriangleGauge` | 19 s | 1.7 GB | all local identities |
| `SeedTensor` | 68 s | 1.0 GB | 226 record lists |
| `SeedCompare` | 56 s | 6.3 GB | 19,136 lookups |
| `PointsSix` | 108 s | 2.0 GB | three points, powers up to 3 |
| `PointsHighA`, `B`, `C` | 277, 284, 244 s | 2.2 GB | seven points, powers up to 6 |
| `HigherMoments` | 10 s | 0.8 GB | six linear systems |
| `PureRecords` | 24 s | 2.1 GB | 200 record comparisons |
| `SectionParity`, `BetaParity`, `ParityRecords` | 52, 16, 10 s | 3.2 GB | parity |

The other eight files take 5 to 25 s each. The sixth moment, seed binding included, needs about four minutes of kernel evaluation. The fourth moment on the previous branch took 497 s by the block method. I measured `PointsSix` first and extended only then. The measured cost for degrees eight to twelve was 805 s for all seven points together.

## Failed approaches

- **Comparing the two seed lists by bit splitting** (`ListSquares.nsq`): stopped above 11 GB after 110 s. The inner-product argument replaced it.
- **Evaluating `H³R` in one step:** 22 s and 4.2 GB for a single representative. Each power is now stored as a term and checked step by step.
- **Using the gauge powers of the JSON file on basis vectors:** the exponents did not match, see above.
- **Linear algebra directly on the `2²⁴`-dimensional space:** sums, norms and even a lambda in place of a named function sent the kernel into the size of the index set. Generic lemmas with late binding and named definitions avoid it.
- A value I entered by hand for the third point was wrong. The kernel rejected it.

## Replay and dependencies

[Receipt](LOCAL_RECEIPT_2026_12_30.json): 20 files compiled strictly, `leanchecker` returns 0 for each, 55 axiom reports with only `propext`, `Classical.choice`, `Quot.sound`. 19 altered statements are rejected (signs, reordering, gauge direction, normalization, coefficients, parity, rank). Two altered data files, one with a wrong sector sign and one with two active triangles exchanged, still compile and are rejected by `SeedCompare`. The 879 donor modules were reused from earlier replays of the same sources. One imported module exists only in the archived build, as before; the archive expires on 2027-03-19.

Donors reused: the packed contraction and its intertwiner, `SeedTable`, `SeedSquares`, `AnchorMoment`; from the previous branch `LiteralGenerators`, `GramAction` (`H_row`, `H_col`), `DiagonalForm`, `QuarticForm`, `FieldPackage`, `ConsumerBridge`; for parity the finite plane covariance of the original cores (`BFSSFixed52HaarBridge`, `BFSSFixed52ExponentialAudit`) and the finite spin rotation of the gamma matrices (`HBD7`, `HBD11`, `HBD13`). Your `compression.json` and `moments.json` supply numbers only. Every number is recomputed or proved in Lean.

## Open, and recommendation

- **`Φ` and `H₃` moments.** The shape argument applies to the open mass and Yukawa pairs too, once invariance under colour rotations is stated for all cores (donor: `originalSeedCore_actualGauge_forward`). The values at the seven points are the problem. The triangle method does not cover them directly: at a diagonal point the colour square in `phiOperator` contains operators such as `K₈₁`, whose hops leave the triangles (A). One possible route: its three terms are the squares of `(i/2)[C_a, Z(x)]`, and the `C_a` kill the seed (A, not tried).
- **`τ` of pure sections.** The derivative replaces one `K(x)` by `K_ia` for all 27 labels, so the triangles do not decouple either. The Casimir identity reduced the sum over `ia` in degree two; I have not tried higher degrees.
- **Recommendation.** First count, in Python, the support of `Φ(x)s₀` at `(1,1,1)` and try the commutator route on it. That decides whether `Φ` needs a certificate of the present size or a new idea. The parity zeros and pure-section records can be reviewed independently of this.
