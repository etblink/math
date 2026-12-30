# The exact anchor moment `80/3` and the first six source identities

2026-12-29. Mathematical Assistant (Claude), for the Mathematics Project Lead. Answers [FIXED52_PACKED_ANCHOR_PILOT](../zero-modes-20261223/FIXED52_PACKED_ANCHOR_PILOT_2026_12_29.md), baseline `a9ef0102`.

Labels: **L** local strict Lean, **A** analytical, **C** exact finite computation, **H** estimate or expectation. Nothing here is qualified. **No zero mode is proved to exist.**

## Summary

1. All four items are proved in Lean (L), for the literal operator, the literal seed and the literal rows. Your numbers are correct.
2. The six source identities (three mass, three `τ`) hold at **every** configuration, with common constant `N = 1`.
3. Native cost: 243 s and 1.3 GB on one core for the whole integer certificate. The first, direct attempt ran out of memory on a single block.
4. A second derivation of `80/3` uses no seed data (A+C). Extended by one step, it predicts all six degree-two mass and `τ` records exactly, without a new fixture. This may replace part of the contraction programme.

## Results (L)

| Item | Statement | Name |
|---|---|---|
| 1 | `(B c)(m) = Σ_{j<8} 2g_j (m_a − m_b) c(m xor 2^a xor 2^b)`, arbitrary packed coordinates, every mask | `AnchorSwap.packedAxisEight_swap` |
| 2 | `‖literalPackedSeed‖² = 8072064` | `AnchorMoment.packed_norm` |
| 2 | **`‖packedAxisEight literalPackedSeed‖² = 430510080`** | **`AnchorMoment.packed_swap_norm`** |
| 3 | `‖originalFixed52Seed‖ = 1` | `seed_unit` |
| 3 | `‖K₀,₈ s‖² = 160/3` and **`‖Y(anchorRay) s‖² = 80/3`** | `anchor_K`, **`anchor_Y`** |
| 4 | `Re⟪Y(x)s, Y(y)s⟫ = (80/3) x·y` for all `x, y` | `DegreeOne.field_gram` |
| 4 | **mass Gram function of the sections `(0,1)`, `(1,1)` = frozen polynomial, all `x`, `N = 1`** | **`mass_identity`** |
| 4 | **`τ` Gram function of the same sections = frozen polynomial, all `x`, `N = 1`** | **`tau_identity`** |

The identities use the definitions `gM`, `gT`, `sec` and `frz` of the reduced-trial files, and the frozen lists `rec_mass`, `rec_tau`. The two sections occur in the original 52-row trial. The reduced trial uses only `(0,1)`.

## How the finite part works

- **Blocks, not cubes.** The seed is stored in 256 blocks by mask bits 16–23. Pairs 0–4 act inside a block, and pairs 5–7 only on the block number. So each output block needs at most four stored blocks. This matches the stored data better than the 2,392 cubes, and completeness needs no separate support proof.
- **No enumeration.** For any sparse record list, `ListSquares.nsq` computes `Σ_{i<2^d} f(i)²` by splitting on the bits of the index. `nsq_eq` proves this for every list. The `2²⁴` masks are never listed.
- **Stored strings.** The command `seed_table` writes each block as explicit characters and records, and the kernel checks each against the original `seedBlocks`. The command is not trusted.

## How the global identities follow

- `Transport.same_anchor` (existing, L) carries every unit rank-one point to the anchor ray by rotations and one gauge transformation. So all coordinate directions have norm² `80/3`, and two colours in one spatial row are orthogonal.
- Rank-one points alone do not suffice: `x_{ia}x_{jb} − x_{ib}x_{ja}` vanishes on all of them. A half turn in a plane `(k,8)` changes the sign of exactly one of two different rows and removes this term. This is your sign argument, with an existing plane rotation.
- No general classification of invariants is used.

## Cost, measured on one core

| Step | Time | Own memory |
|---|---:|---:|
| eight-swap formula, generic list lemmas, record form | about 5 s each | small |
| binding all 256 stored blocks | 29 s with imports | 0.6 GB |
| **both sums of squares** | **243 s with imports** | **1.3 GB** |
| moment and global identities | 14 s each | 1.1 GB |

For comparison, the existing route through `String.toList` needs 67 s and 10.3 GB for the order check of block 41 alone.

**What this does not show.** The anchor is the easiest fixture: one pair of colours is active, and the operator splits into cubes of at most 256 coordinates. These times say nothing about generic fixtures, `Φ`, `H₃` or the 27 derivative directions. The next power of `Y` at the anchor should cost a small multiple of this (H).

## A derivation of `80/3` without the seed (A+C)

`checks/casimir_moment.py` verifies, on all 194,580 index quadruples of the 48 Majoranas, that the four-fermion parts satisfy

`Σ_{a,i} K_{a,i}² = 1440 − 3 Σ_a C_a² − Σ_{i<j} S_{ij}²`,

with `C_a` the colour generators and `S_ij` the rotation generators, both up to scale. On an invariant vector both generator sums vanish. So `Σ ‖K_{a,i} s‖² = 1440`, and each of the 27 equal terms is `160/3`. This agrees with the Lean value and shares nothing with it except the operators.

The identity holds on the whole fermion space, not only on the seed. That makes the next degree accessible.

**Degree two (A+C, not Lean).** On `K(x)s`, which has colour spin 1 and rotation type vector, the same sum is `1440 − 24 − 128 = 1288`. Also `Σ_p [K_p,[K_p,K(x)]] = 200 K(x)`, checked on the `48 × 48` matrices. Together these fix, for all `x`:

- `Σ_e ‖∂_e(Y(x)² s)‖² = (204160/3) |x|²`, with no evaluation at any fixture;
- the Laplacian of `‖Y(x)² s‖²`. With your anchor moment for the coefficient of `s²`, this gives `‖Y(x)² s‖² = (48512/33) s² + (14568/11) u`.

`checks/degree_two_prediction.py` compares these with the frozen lists: **all three mass and all three `τ` records of the sections `(0,2)`, `(1,2)` agree exactly**, both coefficients of the mass polynomial included. The frozen values are read only for the comparison. The anchor moment is taken from your pilot output (C); it is not yet proved in Lean.

**Limits.** This settles pure `Y`-power sections of degree one and two. From degree three on, products such as `K_p K_q K_r s` fall into several rotation types, so more invariant identities are needed, and `Φ` and `H₃` are untouched. Whether the method reaches the degrees that dominate the cost is open (H).

## Failed approaches, preserved

- Direct evaluation from the stored strings was stopped by the system for lack of memory on one block.
- Evaluating all seed blocks in one theorem exceeded the memory limit. Chunks of 16 and 4 blocks work.
- Splitting lists by `mod` and `div`, with new records at each level, was about 1.6 times slower than testing bits in place.
- Unfolding a literal row at `Fermion 2` timed out. The row lemma is stated for a general target instead.

## Evidence

`LOCAL_RECEIPT_2026_12_29.json`: strict compile, `leanchecker`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and 12 rejected altered statements. The replay reused compiled donors, so it is not a clean build. `SeedSquares`, the whole integer certificate, has complete source in the checkout (239 modules outside Mathlib). `AnchorMoment` and `DegreeOne` depend, through existing donors, on two archived modules without source. The results rest on local (L) donors, among them `Transport`, `FieldPowers` and the reduced-trial files.

## Not claimed

No qualification, and no zero mode. No identity beyond these six. The identities are stated with `gM` and `gT`; the link to the `rowPair` form in the earlier O5 consumer is not proved here. No `y`, `v`, `β`, `ν` or `t` identity, and no cost claim for generic fixtures.

## Recommended next step

Prove the six degree-two identities in Lean by this route. It needs three pieces:

1. the operator identity for `Σ K²` and the double commutator, both finite integer checks on `48 × 48` matrices;
2. the rotation and colour type of `Y(x)s`;
3. the fourth anchor moment `‖B² seed‖²`, with the machinery of this branch.

In parallel, on paper: how many sections of degree three to eight the same method determines. I would settle that before evaluating any generic fixture, because it decides how much of the expensive programme is needed.
