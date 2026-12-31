# `Φ` and `H₃` on the triangle sectors, all mass and Yukawa records

2026-12-30. Mathematical Assistant (Claude), for the Mathematics Project Lead. Answers [FIXED52_TRIANGLE_MIXED_CORES](../zero-modes-20261223/FIXED52_TRIANGLE_MIXED_CORES_2026_12_30.md), baseline `2a7688e9`.

Labels: **L** local strict Lean, **A** analytical, **C** exact finite computation, **H** estimate or expectation. Nothing here is qualified. **No zero mode is proved to exist.**

## Summary

1. All five items are proved in Lean (L). Your ordering of `Φ`, your trace reduction of `H₃` and the factor 2640 are correct as stated.
2. The mass and Yukawa premises of the original O5 consumer hold for all 16 × 16 ordered section pairs, with `N = 1` and at every configuration: 512 premises, 156 of them new.
3. The ten `Φ` and nine `H₃` coefficient vectors are the 226 sectors with your 18 tensors, scales `1/den` and signs `ε`. The proved tensors have exactly the SHA-256 digests in your `joint_probe.json`.
4. The O5 premises do not use item 3. They come from a faster direct evaluation, described below.
5. The `τ` and `β` premises that involve `Φ` or `H₃` are open, and so are the other O5 families.

## Results (L)

`w` is the literal seed times `√8072064`, `Z = Σ_c X_c K_{c,i_c}` the field at a diagonal point, `s = Σ X_c²`.

| Item | Statement | Name |
|---|---|---|
| 1, 2 | `√2 Φ(x)w = 160 s Zw − Z³w − Σ_{d<c} A_dc² Zw`, `A_dc = X_d K_{c,d} − X_c K_{d,c}`, in the literal order | `phi_eval`, `phi_array` |
| 1 | the literal ordered tensor at a diagonal point is a spatial trace insertion with coefficients `t_dc = X_c(10X_d² − 2s − 4X_c²)` | `tensor_diag`, `contraction_eq` |
| 1 | twice the middle ordering is the sum of the left and right orderings | `H3Algebra.middle` |
| 1 | the traceless bilinears `Σ_i D_i w`, `Σ_i E_i w` vanish, so the right ordering kills the seed | `dd_all`, `ee_all` |
| 1, 2 | the left ordering is one short array: `Σ_{i=1}^9 r_i w = 3328 u_cd`, integers `\|u_cd\| ≤ 60` | `left_sum`, `u_all` |
| 1, 2 | **`H₃(x)w = −(416/(55√2)) Σ_{c≠d} t_dc u_cd`**, starting from the literal `1/(2√2 · 330)` | **`h3_array`** |
| 2 | the ten coefficients of `Φ` as 72 ordered words, the nine of `H₃` as pairs of `u_cd` | `phi_words`, `h3_words` |
| 3 | **one coefficient each: the 226 sectors with its 18 tensors, scale `(7/den) ε g`, are 7 times the coefficient** | **`Phi***.out`, `H3***.out`** |
| 3 | **`Φ(X)s₀` and `H₃(X)s₀` as sums over monomials and sectors, factors `1/(7√2)` and `1/(7 · 2640√2)`** | **`phi_tensors`, `h3_tensors`** |
| 5 | `Re⟪Y^p F, Y^q G⟫` is zero for odd total degree, else a combination of `s^a u^b v^c`, for all families | `cform_odd`, `cform_even` |
| 5 | the 34 inner products of the cores that the records need, for all `x` | `m_SS_14` … `m_HH_10` |
| 5 | **mass and Yukawa premises, 256 ordered pairs each, `N = 1`** | **`O5_mass_all`, `O5_y_all`** |

The 512 pairs contain the wrong-parity ones, where both sides are zero.

## Critical examination

- **Order in `Φ`.** The colour square stands to the left of the field. The two orders give different vectors already at `(1,2,3)` (C), and the statement with the other order is rejected (control). In coefficients: the words `K_{c,d}K_{c,d}K_{e,e}` act on `w` from the right.
- **Trace reduction of `H₃`.** The step that needs care is the middle ordering. It is not equal to the left or right one. Only the sum over the harmonic tensor removes the double commutators, because the colour matrices satisfy `E_c³ = E_d²E_c + E_dE_cE_d + E_cE_d²`. I proved this for the operators, not only on the seed.
- **2640.** The literal prefactor is `1/(2√2 · 330)`. Your `W4` is four times the contraction, hence `4 · 2 · 330 = 2640`. In my arrays `W4 = −19968 Σ t_dc u_cd` and `19968/2640 = 416/55`. Halving 2640 is rejected (control).
- **Sign `ε`.** It is `−1` on 49 sectors. With `ε = 1` everywhere the certificate fails, although it drops out of every surviving mass and Yukawa pairing, as you say.
- **Denominators.** The two representatives with `den = 7` cover 16 sectors. Only `H₃` needs the `7`: every `Φ` coefficient is an integer multiple of the seed scale in all 226 sectors (C). I use the common factor 7 instead of rational scales.
- **Two by-products** of the polynomials: `Re⟪Φ, H₃⟫ = 0` at every configuration, and `H₃(x)s₀ = 0` where the three diagonal entries are equal.

I found no error in the note.

## Method, where it differs

The tensor trees of the previous assignment were too slow for ten coefficients and mixed powers. The new engine stores the seed as seven integer arrays, one for each block occupation, each inside one large natural number (56 bits per entry, at most 160,000 entries).

- A contraction is a few masks and shifts of that number. The kernel does them with its built-in integer arithmetic, 0.4 s on the largest array.
- One mask certifies that no entry overflows. One digit of one product is an inner product.
- `u_cd` is stored and checked. That `Σ_i r_i w` is this array follows from four inner products per block and invariance under row rotations, so labels outside the diagonal are never evaluated.
- For item 3, the source array has squared length `n`, the sector family `c²n`, and their inner product is `cn`. So the family is `c` times the array. The tensors are extracted by an untrusted command and checked by these three numbers.

## Cost

Two cores, 16 GB. Wall time in the replay and peak anonymous memory of one strict compile. All 62 files take 51 minutes.

| Benchmark or file | Time | Memory |
|---|---:|---:|
| item 4: `Φ` coefficient `X₀³`, source and 18 tensors (`JPhi300`) | 74 s | 6.0 GB |
| item 4: `H₃` coefficient `X₀³`, source and 18 tensors (`JH3300`) | 49 s | 4.8 GB |
| other `Φ` coefficients | 81–107 s | 7.0–10.8 GB |
| `X₀X₁X₂` of `Φ`, three files | 129 s | 6.8 GB |
| other `H₃` coefficients | 50–74 s | 5.7 GB |
| traceless bilinears, left ordering (`Traceless`, `LeftG`, `LeftU`, `LeftB`) | 319 s | 8.6 GB |
| Gram values at ten points, one file each | 54–93 s | 5.3–8.8 GB |
| `MixedMoments`, `MixedRecords` | 30, 79 s | 1.5 GB |

In the `Φ` benchmark, 34 of the 42 s of kernel time are the 226 sector lookups; checking the source array takes about 5 s. The `Φ` array at the integer point `(1,2,3)` takes 8 s and 4.5 GB on the largest block.

**Bottleneck:** memory, not time. Kernel caches hold every intermediate array. Twelve words in one file exceed 11 GB, hence the split of `X₀X₁X₂`.

## Failed approaches

- 112-bit entries with one selection per matrix entry: more than 13 GB for one `Φ` array. Grouping entries by offset and 56-bit entries solved it.
- `Nat.pow` with a result above `2^24` bits: the kernel does not reduce it. Shifts do.
- All left orderings in one file: more than 13 GB. An expression bound of `2^36`: too large with the coefficient 471360.
- Record comparison by the quadratic polynomial test: more than 12 GB. Comparing along a fixed list of exponents takes 1.5 GB.
- Rewriting in the `2²⁴`-dimensional space: elementary list identities ran for minutes in the kernel. All such lemmas are now stated for a general inner product space and applied once.

## Replay and dependencies

[Receipt](LOCAL_RECEIPT_2026_12_30.json): 62 files compiled strictly, `leanchecker` returns 0 for each. A traversal of all 4,832 constants of these files, 790,248 with their dependencies, finds only `propext`, `Classical.choice`, `Quot.sound`. 15 altered statements are rejected (order, signs, normalization, coefficients, one record scale). Two altered certificates are rejected as well: `ε = 1` everywhere, and no denominators.

The replay took two passes. The first compiled and checked everything and then stopped at a control whose text occurred twice in its file. The second kept those files and ran all controls. The 896 donor modules were reused from earlier replays of the same sources. One directly imported module exists only in the archived build, as before; the archive expires on 2027-03-19.

A control of mine was wrong at first: I expected `Φ` to need the denominators. It does not, and this is how I noticed it.

Donors reused: triangle data, sector binding, `TensorTree`, `InvariantPowers`, `SeedMoments`, `PureRecords`, `SectionParity`, `ConsumerBridge` from the previous branch; `ColourSpin`, `CasimirAlgebra`, `FieldPackage`, `LiteralGenerators` before that; the literal cores of `BFSSFixed52PolynomialCores` and the archived trial rows. Your JSON files supply numbers only. The Gram sums and polynomials were computed first in Python (C) and are proved in Lean.

## Position of the O5 premises

Ordered pairs out of 256 per family, all with `N = 1`:

| Family | Proved | Open |
|---|---:|---:|
| mass | 256 | 0 |
| Yukawa | 256 | 0 |
| `τ` | 144 | 112 |
| `β` | 136 | 120 |

The `ν`, `t` and `v` families are not treated here. Eight more `β` pairs (left degree 5 or 7, right degree 1) should follow from the mass pairs that are now proved (A).

## Open, and recommendation

`main` moved to `3b3147cc` while this work ran. Your new note there reconstructs `ν`, `t`, `v`, `τ` and `β` by computation (A+C). I have read it but not checked it. It names this core binding as the prerequisite for the native work, and the binding is now available.

- **`ν`, `t`, `v` first.** By your diagonal formulas they need only the field, the three diagonal contractions and the derivatives of the coefficient arrays. The present engine has all of these. The occupation term of `v` is a constant on each of the seven arrays: every block holds `k` particles, so `48 − 4N = 48 − 16k`. The number of inner products is comparable to that of the mass records, so I expect a similar cost (H).
- What these three families still need in Lean is the shape of a symmetric colour tensor, and the operator identity for `v`.
- **`τ`, `β` after that.** Your bilinears change the occupation of up to two triangles. If these lie in different blocks, the result leaves the seven arrays, and larger arrays or your local transition maps are needed. I have not tested which case occurs.
