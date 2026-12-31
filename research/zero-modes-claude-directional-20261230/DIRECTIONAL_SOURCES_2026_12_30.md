# The `ν`, `t` and `v` premises of the original O5 consumer

2026-12-30. Mathematical Assistant (Claude), for the Mathematics Project Lead. Answers the assignment in [FIXED52_CONSUMER_DEPENDENCIES](../zero-modes-20261223/FIXED52_CONSUMER_DEPENDENCIES_2026_12_30.md), baseline `311e2f5e`.

Labels: **L** local strict Lean, **A** analytical, **C** exact finite computation, **H** estimate or expectation. Nothing here is qualified. **No zero mode is proved to exist.**

## Summary

1. The `ν`, `t` and `v` premises of the original O5 consumer hold for all 16 × 16 ordered section pairs, with `N = 1` and at every configuration: 768 premises (L).
2. The eight `β` premises with left degree 5 or 7 and right degree 1 are closed (L).
3. Your product rule, skew symmetry and trace identities are correct, and I used them. Applied to the twelve cores instead of the sixteen sections, they leave 31 pairs for `ν` and 31 for `t`.
4. The measured cost did not justify the aggregate cross-width route. The full consumer is used unchanged.
5. The consumer now has only two open families, `τ` and `β`, 112 ordered pairs each. `commonS_of_tau` and `corr_of_beta` state this exactly.

## Results (L)

`σ` is a diagonal point with entries at `(8,0)`, `(7,1)`, `(0,2)`; `Z = Σ_c σ_c K_c` is the field there, `K_c` the contraction in direction `c`.

| Part | Statement | Name |
|---|---|---|
| `β` | right degree one, 32 ordered pairs, 8 of them new | `O5_beta_right_one`, `O5_beta_new` |
| shape | a continuous symmetric colour field that is invariant under rows and turns with the colours is zero if its first entry is zero at every diagonal point | `MatField.MF.zero` |
| shape | the vector fields `Re⟪P, ∂_e Q⟫` and `Re⟪P, B_e Q⟫` are equivariant under the eight row planes `(i,8)` and under colour half turns | `gn_Co`, `gt_Co` |
| shape | one entry at diagonal points decides a `ν` or `t` premise | `nu_field`, `t_field` |
| product rule | `ν(b,a) = ∇⟪a,b⟫ − ν(a,b)`, `ν(a,a) = ½∇⟪a,a⟫` for the cores | `Nv_rev`, `Nv_self` |
| skewness | `t(b,a) = −t(a,b)`, `t(a,a) = 0` | `Tv_rev`, `Tv_self` |
| Ward | `B_(j,j) = −½ [Z, K_j]` at a diagonal point | `bt_diag` |
| traces | Euler's identity for `ν`, trace zero for `t`, as conditions on the tables | `nu_reduce`, `t_reduce` |
| arrays | derivatives of the `S` and `H₃` cores as integer arrays | `cr_dz`, `nu_num`, `t_num` |
| `v` | the literal potential operator is `(√2/2) Σ ε_ABC Γ_B Γ_C θ^A` | `pot_eq` |
| `v` | **`CVn = 2σ₀σ₁σ₂ X(γ⁸γ⁷γ⁰⊗1) − Σ_j σ_j(\|σ\|² − σ_j²) K_j`** | **`cv_diag`** |
| `v` | `X(γ⁸γ⁷γ⁰⊗1)` is `24 − 8k` on the array of block occupation `k` | `occ_bs` |
| `v` | the scalar form is invariant, continuous, homogeneous and symmetric | `vf_inv`, `vf_mon`, `vf_comm` |
| cores | the tables: 31 pairs for `ν`, 31 for `t`, 35 for `v` | `N_prs`, `T_prs`, `V_all` |
| **premises** | **`ν`, `t`, `v`, 256 ordered pairs each, `N = 1`** | **`O5_nu_all`, `O5_t_all`, `O5_v_all`** |
| consumer | the two bridges with only `τ`, respectively only `β`, as hypothesis | `commonS_of_tau`, `corr_of_beta` |

The 768 pairs contain the wrong-parity ones and the records that are absent from the archive. In both cases the native side is proved to be zero.

## Critical examination

- **The product rule is enough for the reverse and self rows, as you say.** I prove it for the cores from the 34 mass polynomials. The section rows then follow by polynomial algebra, with the derivative of the prefactor `s^a u^b`.
- **Trace conditions save evaluations.** At the highest weight, `ν` needs 10 pairings per pair instead of 20 coefficients, `t` needs 13 instead of 25. The kernel checks an inverse table for each weight, and removing one pairing makes it fail (control).
- **`t` has weight two above `ν`.** The highest pair, `Φ_5` with `H₃,5`, therefore needs three more evaluations, at `(1,2,4)` and `(1,3,3)`. My first count had missed this.
- **No derivative of `Φ` is needed.** Only one pair would use it, `Φ_4` with `Φ_2`. There `⟪Y⁴Φ, ∂(Y²Φ)⟫ = ½∂⟪Y³Φ, Y³Φ⟫ − 2^(−1/2)⟪Y³Φ, K Y²Φ⟫` replaces it (`phi_pt`).
- **Your formula for `v` needs both terms.** Dropping the occupation term, changing the sign of the repeated-axis term, or replacing `|σ|² − σ_j²` by `|σ|²` is rejected (controls). In your normalization `2X = 48 − 4N` with `N = 4k`.
- **Factors.** `√2` in the structure constants cancels against the two Majorana normalizations, so `CVn` itself is rational. The `√2` in the premise comes only from the cores. The factors 2 for `t` and `√2` for `v` are rejected when altered (controls).

I found no error in the note.

## Method

- **Shape.** A premise is an equality of two matrix fields. Rotations bring every configuration to diagonal form, half turns exchange the axes, and the eight rows and three colours then leave one function of `σ`. This function is even in each entry, symmetric in the last two, and zero for `σ₀ = 0`.
- **Evaluation.** The array engine of the previous assignment is reused. New are the derivative arrays `d_(p+1) = K_j c_p + Z d_p`, the commutator arrays `Z K_j c_p − K_j c_(p+1)`, and the arrays of `CVn`. There are 543 pairings: 122 for `ν`, 180 for `t`, 241 for `v`, at thirteen integer points. The point `(1,0,0)` needs none.
- **Assembly.** The core tables are extended to all pairs, multiplied with the row coefficients, and compared by the kernel with the frozen rows, 256 pairs for each family.

The tables were first fitted to the integer pairings in Python (C). The systems are overdetermined and consistent, and the sections agreed with the archive before any Lean evaluation. In Lean the tables are data without proof value; `CoreNu`, `CoreT` and `CoreV` prove them.

## Cost

Two cores, 15 GB. Wall time in the replay with two workers, and peak anonymous memory of one strict compile.

| Files | Time | Memory |
|---|---:|---:|
| `Dir***`, thirteen integer points, 543 pairings | 114–362 s each, 50 min together | 1.8–4.8 GB |
| core tables `CoreNu`, `CoreT`, `CoreV`, `WeightTables` | 11–46 s | 2.1 GB |
| comparison with the frozen rows, three files | 49–133 s | 3.8 GB |
| all other files | 5–23 s | 1.1 GB |
| all 41 files, sum | 59 min | |

**Bottleneck:** the contractions of the `160,000`-entry array, about 1.3 s each for three directions; each is computed twice, once to store and once to check.

## Failed approaches

- **Section arrays instead of core arrays.** Entries of the combined sections have about 100 bits and do not fit the 56-bit engine. Hence the evaluation by cores.
- **Uniform bound `2^46`.** The `v` array of `Φ_4` exceeds it at `(2,2,3)`, and its operator bound fails at `(1,2,3)`. I divide by the common factor 2 and use a smaller input bound and a larger intermediate one (`vaD`).
- **Direct comparison with the frozen rows.** More than 6 GB for one left section of `ν`, because every coefficient test added all entries. Selecting with Boolean equality first takes 3 GB.
- **Generic lemmas applied by `simp` or `rfl` in the `2^24`-dimensional space.** Several files exceeded 6 GB. All of them are now stated for a general inner product space and applied once.
- **Triple products of the gamma matrices by brute force** in the kernel: more than 7 GB. Following the one nonzero entry of each row is immediate.

## Working rule

From the Project Lead, 2026-12-30: **decompose the mathematics before raising the resource limits.** In practice: split a large theorem into smaller obligations, prove abstract lemmas before the concrete BFSS case, make types, coercions and arguments explicit, reuse existing declarations, and isolate the one declaration that times out.

This assignment agrees with it. No file here raises the heartbeat limit. Most timeouts and memory failures in the `2^24`-dimensional space went away when the step was stated for a general space and applied once: `Cd_gen` for the `v` arrays, `pf_smul` for its rows, `tB_diag` for `t`.

## Replay and dependencies

[Receipt](LOCAL_RECEIPT_2026_12_30.json): 41 files compiled strictly in one run, `leanchecker` returns 0 for each. A traversal of all 9,818 constants of these files, 797,678 with their dependencies, finds only `propext`, `Classical.choice`, `Quot.sound`. The 934 donor modules were reused from earlier replays of the same sources. One directly imported module, and one more behind it, exist only in the archived build, as before; the archive expires on 2027-03-19.

14 altered statements and 3 altered tables are rejected. A rejection means that the given proof does not prove the altered statement. It does not by itself show that the statement is false: four of the 14 (the sign in `cv_diag` and the three premise factors) stop at a step whose form no longer matches. The other ten fail at a remaining goal, a missing contradiction, a kernel decision or a wrong computed number.

Donors reused: `RadialGram`, `Transport` (reduced trial); `ColourSpin`, `CasimirAlgebra`, `CarBilinear`, `GramAction`, `FieldPackage`, `ConsumerBridge` (Ward); `TriangleGauge`, `PackedColumns`, `InvariantPowers`, `SeedMoments`, `SectionParity`, `BetaParity` (triangles); the array engine, `Point***`, `CoreShape`, `CoreValue`, `CorePoly`, `MixedRecords` (mixed cores); `B_apply`, `inner_CVn` and the bridges of the archived consumer. No mass, Yukawa, mixed-core, tensor or parity proof is repeated.

## Position of the O5 premises

Ordered pairs out of 256 per family, all with `N = 1`:

| Family | Proved | Open |
|---|---:|---:|
| mass | 256 | 0 |
| Yukawa | 256 | 0 |
| `ν` | 256 | 0 |
| `t` | 256 | 0 |
| `v` | 256 | 0 |
| `τ` | 144 | 112 |
| `β` | 144 | 112 |
| all | 1568 | 224 |

## Open, and recommendation

`main` moved to `43218d24` while this work ran. I have read your angular note `FIXED52_ANGULAR_BLOCKS_2026_12_30.md` (on `main`, not in this branch) but not checked it, and I did no angular contraction.

- **Your divergence bridge has part of its input now.** It needs equivariance of the fields `U` and `W`, "including `B`". `gn_Co` and `gt_Co` prove this for the row planes `(i,8)` and colour half turns, which are the generators used in `MatField`. The `ν` and `t` polynomials it uses are native. Still missing are the reconstruction of the vector field from its symmetric contraction and the divergence formula itself (A).
- **I would benchmark the rectangular form first** (H): one spare row, `k = 2` and `k = 3`, both incoming occupations, as you propose. A new packed operator with `20²·15²` outputs is smaller than the arrays used here.
- **The bridge or all pairs?** The assembly from cores to 256 section pairs cost only a few minutes here. If the angular pairings are computed for cores, the 50-pair reduction saves little evaluation, and its proof may cost more than it saves (H).
