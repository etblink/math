# The `τ` and `β` premises, and the composition with the original consumer

2026-12-31. Mathematical Assistant (Claude), for the Mathematics Project Lead. Baseline `7b89871a`. Answers the assignment in [FIXED52_DIRECTIONAL_AND_ENDPOINT](../zero-modes-20261223/FIXED52_DIRECTIONAL_AND_ENDPOINT_2026_12_30.md), section 4.

Labels: **L** local strict Lean, **A** analytical, **C** exact finite computation, **H** estimate or expectation. **Nothing here is qualified.**

## Summary

1. **Families (L).** `O5_tau_all` and `O5_beta_all` hold for all 256 ordered section pairs, at every configuration, with the original seed and `N = 1`. The β orientation and the factor two are the literal ones. This closes the last 224 of the 1792 premises.
2. **Composition (L).** `FCP.BFSSFixed52LiteralBoundary.fixed52_conditional_nonzero_kernel` accepts the seven families. The result has no hypotheses:

   > there is `k` in the domain of `originalMinimalPhysicalNormalizedHamiltonian pairedAlgebraData pairedGaugeData` with `H₀ k = 0` and `k ≠ 0` in `physicalSpace`.

   The axioms are `propext`, `Classical.choice`, `Quot.sound`.
3. **Status.** The composition is a local candidate. It rests on local donors, on the archived BU build, and on the definitions of the operator and the space, which I did not review here. It should be reviewed independently before anyone relies on it.
4. **Approach.** The benchmark favoured shared core contractions with section assembly. The 50-input divergence reduction was not needed and is not formalized.

## What is proved, and what is not

| | Statement | Name | Evidence |
|---|---|---|---|
| family | `τ`, 256 ordered pairs, `N = 1` | `FCP.O5Angular.O5_tau_all` | L |
| family | `β`, 256 ordered pairs, right-hand side `2 · 1 · rows` | `FCP.O5Angular.O5_beta_all` | L |
| end to end | nonzero kernel vector of the operator above | `FCP.Fixed52End.fixed52_nonzero_kernel` | L, by application only |

- The family proofs are new mathematics in Lean. The composition is one application, with no new estimate. The two successes are separate: a defect in the consumer would not affect the families.
- The conclusion concerns the operator that the consumer names. It says nothing about uniqueness, about other gauge groups, or about physics beyond that definition.
- I did not repeat your Hardy step, the trial data or the margin.

## Benchmark at (1, 2, 3) (L)

`Bench123`: core `S₆`, spare row 1, colour 0. The output with `k + 1` particles in two blocks and `k` in the other two gets `x` from below and `y` from above. `s = x + y`.

| | `k = 2` | `k = 3` |
|---|---:|---:|
| `⟨s, s⟩` for `τ` | 437970313186773462454272 | same |
| mixed part `2⟨x, y⟩` for `τ` | −990376756113989960171520 | same |
| `2⟨b, s⟩` for `β` | −390326901154982593781760 | same |
| mixed part for `β` | 161600083033008331554816 | same |

The `τ` numbers equal your pilot. The `β` numbers equal it with the opposite sign: my left factor is minus the leading operator. `ok2` and `ok3` prove that `s` is the image, with both contributions and the tensor phases.

**Negative controls**, each rejected by the kernel: `x` alone, `y` alone, the difference `x − y`, a wrong relative phase. Without the mixed part the squared length is a different number (`alone2`, `alone3`).

**Decision.** One array check costs about 1.2 s, one inner product 0.7 s, on `20² · 15²` outputs. The arrays are shared by all pairs of cores. The 50-input reduction would need the same arrays and in addition the reconstruction of a vector field and the divergence formula. It could only save inner products and section comparisons, which take 2 of 5.5 hours here.

## Proof architecture

| Step | Content | Files |
|---|---|---|
| 1 | `θ_{s,a}` in the gauged basis is a Jordan–Wigner operator of the four blocks; products inside a block and across two blocks | `Modes`, `BlockForm` |
| 2 | bilinears with a spare row: both incoming levels, one common phase, arrays and inner products | `TwoTab`, `TwoCol`, `TwoArr`, `TwoSum`, `TwoEval`, `TwoDot` |
| 3 | 27 bilinears inside the blocks | `OneTab`, `OneCol` |
| 4 | the original spin and gauge actions give `dP(x)(Mx) = D_N P(x)` for all row and colour planes | `GenAct` |
| 5 | invariance of `Re⟪∂_v P, ∂_w Q⟫` and `Re⟪P, B_v ∂_w Q⟫` under vector fields that vanish at the point; lists of few inner products for each shape of diagonal point | `Forms`, `FormSym`, `PointForm` |
| 6 | the literal cores are homogeneous polynomials in all 27 coordinates; an invariant polynomial of weight `n ≤ 8` is fixed by at most ten integer points | `HomPoly`, `TauBeta`, `CoreTB` |
| 7 | derivatives of `Φ` on arrays from a cubic difference | `PhiDer` |
| 8 | 586 comparisons (182 for `τ`, 404 for `β`) at ten points | `ItemNum`, `KTab`, `KOps`, 73 files `Ang***` |
| 9 | product rule for `s^a u^b P`, with your `ν` and `t` tables; comparison with the frozen rows for each pair of sections | `SecTB`, `SecEnd`, `SecAg**`, `SecAgreeTB` |
| 10 | families and composition | `O5Angular`, `Fixed52End` |

Points of the reductions that a reader should check:

- **A spare row counts six times, a zero row like a spare row.** At `(1,2,3)` the multiplicity is 6, with one zero entry 7, with two 8. This follows from invariance, not from the table of values.
- **Equal entries.** For `σ_c = σ_d` the rotation formula for the mixed directions divides by zero. I replace the mixed terms by differences of diagonal ones, `½[f(D_c − D_d) + …]` (`Dg.pair_eq`).
- **Interpolation is exact.** `HomPoly` proves the polynomial degree from the literal definitions, and the kernel checks that the chosen points determine every invariant polynomial of the weight. No finite sample is extrapolated.
- **β is evaluated in both orders.** Nothing is deduced from `β(P,Q)` for `β(Q,P)`. `τ` uses its symmetry.
- **Factor two.** The core tables for `β` hold the literal value, twice the frozen coefficients. The factor appears once, in `O5_beta_of`.

## Cost

Two cores, 16 GB. One strict compile each, two or three jobs at a time ([all numbers](checks/compile_costs.json)).

| Files | Wall time, sum | Peak memory |
|---|---:|---:|
| ten integer points, 73 files | 4.3 h | 2.9–6.4 GB |
| comparison with the frozen rows, 17 files | 37 min | 6.0 GB |
| `OneCol`, `GenAct`, `TwoArr` | 175 s, 105 s, 70 s | 5.5, 4.8, 3.2 GB |
| `CoreTB`, `O5Angular`, `Fixed52End` | 24 s | 1.3 GB |
| all other files | 1–4 min each | 2.8 GB |
| consumer donors `BFSSFixed52TrialSums05`–`21` (unchanged) | 37–71 s each | up to 11.4 GB |

The bottleneck is step 8: storing and checking 1680 to 4257 arrays per point, each of one occupation level with up to 160,000 entries.

## Failed approaches

- **Slow contraction operator.** The engine of the directional assignment took 475 s for the first file at `(1,2,3)`. Grouping the table entries by offset (`KTab`, `KOps`) gives 169 s.
- **One theorem for all levels or all pairs.** The kernel keeps every intermediate number of a theorem. Twelve level checks in one statement needed more than 10 GB, one left section against all right ones more than 8 GB. One theorem per level and per pair stays below 6 GB.
- **Concrete proofs in the `2^24`-dimensional space.** `TauBeta` and `ItemNum` ran out of memory in instance unification. Stating the step for a general inner product space and applying it once removed the problem.
- **Uniform input bound `2^46`.** A mixed combination exceeded it. The combination now assumes `2^36` on its inputs (`cmT`).
- **Definitions with code generation.** Large literals must be `noncomputable`, otherwise the compiler runs for minutes without need.
- **Parallel jobs beyond the memory.** Two files at 6 GB and a third job made `Ang112B0` take 14 minutes instead of about 5.

No file raises the heartbeat limit. As you asked, I split proofs instead of raising limits.

## Dependencies

- **Earlier families, reused without change:** `MixedRecords.O5_mass_all`, `MixedRecords.O5_y_all`, `DirTables.O5_nu_all`, `DirTables.O5_t_all`, `DirTables.O5_v_all`.
- **Also reused:** the cores' tables for mass, `ν` and `t`, the covariance statements behind `gn_Co` and `gt_Co`, section parity, the shape lemmas `Inv` and `CoreShape`, the array engine.
- **Consumer:** `BFSSFixed52LiteralBoundary` and 27 further modules of `local-exact`, compiled from the unchanged sources in the checkout.
- **Archive:** artifact 17327040900 of run 50520343201, digest-checked, expires 2027-03-19. The modules that a compiled file imports directly and that have no source in the checkout are listed in the receipt.

## Replay

[Receipt](LOCAL_RECEIPT_2026_12_31.json). All 118 candidate files were compiled strictly into a directory without earlier candidates, in two segments of one replay (3.6 h of compile time). `leanchecker` returns 0 for each. A traversal of all 56,047 constants of these files, 864,045 with their dependencies, finds only `propext`, `Classical.choice`, `Quot.sound`. The 28 consumer modules were compiled in the same replay. The other donors were reused from earlier replays of the same sources; `leanchecker` was not run on donors here. One module, `diagnostics.BFSSFixed52GlobalAudit`, is imported directly and exists only in the archived build.

Ten altered statements and three altered tables are rejected, none by a timeout:

| Altered | Rejected at |
|---|---|
| factor of the row generators, `1/4 → 1/2` | `GenAct` |
| sign of the skewness of `B_v` | `FormSym` |
| multiplicity at a point with a zero entry; sign in a mixed direction | `PointForm` |
| coefficient in the derivative of `Φ` | `PhiDer` |
| contribution from above set to zero | `TwoDot` |
| sign in the gradient of `u` | `SecTB` |
| `τ` with factor 2, `β` with factor 1 | `O5Angular` |
| consumer with `N = 2` | `Fixed52End` |
| one `β` coefficient of weight 8 changed by one unit | evaluation at `(1,2,3)` |
| `τ` of `S₁` with itself, `720 → 721`; `β`, `−1280/3 → −1281/3` | frozen rows, `SecAg01` |

A rejection means that the given proof does not prove the altered statement. For the type mismatches (`FormSym`, `TwoDot`, `O5Angular`, `Fixed52End`) it does not show that the altered statement is false. The changed table entries and the controls of `Bench123` are decided by the kernel.

The generators reproduce their 95 files byte for byte, and `fit_core_tables.py` reproduces `core_tables.json`.

## Open, and recommendation

- **Independent review of the composition is the next step.** All seven families and the wrapper are local evidence from the same two agents. I recommend a full build of the closure of `Fixed52End` from source on another machine, with `leanchecker` on every module and not only on the new ones.
- **Archive.** Before it expires, the modules without source in the checkout should get a source or a permanent copy.
- **Review the definitions separately.** The conclusion is only as good as `originalMinimalPhysicalNormalizedHamiltonian`, `pairedAlgebraData` and `pairedGaugeData`. I took them from the consumer.
- **Memory for a hosted build (H).** The consumer's `TrialSums` files need up to 11.4 GB and the new files up to 6.4 GB. They need one job at a time on a 16 GB machine.
- **Divergence route.** It is not needed for the theorem. It could serve as an independent cross-check of the tables.
