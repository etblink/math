# FIXED52 enclosure route: scoping (2026-12-21)

December 21, 2026 Pacific. Owner request of 19:56: scope proving the margin with rigorous enclosures instead of exact O5 discharge, starting from the [error-budget memo](FIXED52_ENDPOINT_ERROR_BUDGET_2026_12_19.md). The owner did **not** authorize the estimated 100–1,000 kernel-hours, and none were spent. This is an inquiry, not an endorsement of the route.

Evidence labels: **Q** CI-qualified, **L** local strict Lean replay, **A** analytical, **C** computation (exact unless marked float), **H** hypothesis. Nothing here is Q. Mathematical qualification implies nothing physical.

## Verdict

1. **Weaker statement (L).** The weakest sufficient statement within the current architecture is `regulatedHardyConstant · literalA < literalMass`. It needs no condition on `literalH`. With the qualified rational bound on the constant, `66·literalA < 25·literalMass` suffices. On the frozen values its slack is 1.135%, against 0.445% for the ε = 1/4 margin that BU/BW consume. This implication passes local strict replay.
2. **Enclosures and the dominant cost (C, A).** Enclosures could, in principle, replace exact O5 identities. But they cannot avoid **computing** the O5 data: every family, section pair and fixture is needed, at about 23 bits of relative precision. Those data are exact integers of moderate size, so in the Lean kernel an enclosure costs at least as much per operation as the exact mod-p or integer arithmetic. The enclosure route therefore does not reduce the dominant cost.
3. **The margin is relational (C).** The margin is a catastrophic cancellation:
   - Family contributions to `literalA` sum in absolute value to about 2,031·A; section pairs to about 35,700·A.
   - No subset of families, sections or seed states carries it.
   - Truncation, section dropping and family dropping all fail. Each failure is measured below and kept as a negative result.
4. **Rank-lifting audit (A, C).** The two modular rank-lifting arguments are sound:
   - Seed uniqueness dim ≤ 1.
   - Cyclic dimension ≥ 151 at (1,2,3).

   Both are conditional on the identification of the Fock model, which is A. One docstring rationale needs correcting; the conclusion is unaffected. See §6.

## 1. Weakest sufficient statement

The endpoint chain in qualified code holds at **every** regulator ε > 0 with the same constant:

- `original_kernel_of_fixed_weighted_trial hε` (G18HBD68E);
- `normalized_weighted_graph hε` (BS);
- `normalized_weighted_energy_integral hε : ‖output‖²/16 = (literalA + ε²·literalH)/literalMass` (BT).

The floor is therefore 1 − C·(A + ε²H)/M for every ε > 0.

As ε → 0 this tends to 1 − C·A/M, whatever real number H is. So:

```
C · literalA < literalMass   ⟹   ∃ ε > 0, C·(A + ε²H)/M < 1   ⟹   ∃ k, H₀ k = 0 ∧ k ≠ 0.
```

[`BFSSFixed52AuxMarginEndpoint.lean`](local-exact/candidates/BFSSFixed52AuxMarginEndpoint.lean) is a local candidate: not staged, not qualified. It proves:

- `literal_kernel_at`: the endpoint at any ε;
- `small_regulator_step`: pure real analysis;
- `aux_margin_nonzero_kernel` (true constant) and `aux_rational_margin_nonzero_kernel` (66/25);
- `quarter_margin_implies_aux`, given H ≥ 0. This shows the new hypothesis is never stronger than the old one.

All roots use only propext, Classical.choice and Quot.sound. The candidate was elaborated with the strict CI flags against the restored BU closure (artifact 17327040900), then replayed with stock `leanchecker`: elaboration 27 s, replay 36 s. Evidence: [receipt](local-exact/candidates/BFSSFixed52AuxMarginEndpoint.receipt.json).

| Sufficient statement | Constant | Slack f | Max symmetric rel. error on (M, E) |
| --- | --- | --- | --- |
| ε = 1/4 (BU/BW) | 66/25 | 0.004450 | 0.00223 |
| ε = 1/4 | C_H = (36+8√14)/25 | 0.005456 | 0.00274 |
| ε → 0, A only | 66/25 | 0.011352 | 0.00571 |
| ε → 0, A only | C_H | 0.012352 | 0.00621 |

What this changes:

- The target scalar becomes two literal integrals instead of three.
- The slack grows 2.55×.
- The H side of the native bridge is no longer needed for existence.

What it does not change: all seven O5 families feed `literalA`. Mass, y, τ and ν enter through the common integrand; t, β and v enter through the corrections, as in `audit_mgf_integral.py`. **No O5 family is removed.**

Further weakening beyond this point would need a different trial, which would lose the AL Haar-fixedness and seed binding. That is out of scope.

## 2. Can rigorous enclosures establish it without exact O5?

The analysis uses [`family_breakdown.py`](local-exact/enclosure_route/family_breakdown.py), C. It re-executes the pinned MGF assembly with the contribution loop instrumented. Its totals equal the audit exactly.

**Family shares of A and of H** (multiples of the respective total):

| Family | Share of A | Share of H |
| --- | --- | --- |
| mass | +874.4 | +920.5 |
| y | −742.8 | −813.5 |
| ν | −230.7 | −265.5 |
| τ | +135.8 | +159.5 |
| v | −41.5 | — |
| β | +5.69 | — |
| t | +0.132 | — |

**Cancellation factors κ = Σ|terms| / |total|:**

| Total | Width blocks | Families | Section pairs | Rows |
| --- | --- | --- | --- | --- |
| A | 20.4 | 2,031 | 35,720 | 56,072 |
| H | 23.2 | 2,159 | 36,683 | 59,254 |
| M | 1 | 1 | 25.6 | 27.0 |

From these, [`precision_budget.py`](local-exact/enclosure_route/precision_budget.py) gives the precision that enclosures of the O5 data must reach:

| Statement | Per family | Per section pair | Per row | Bits per row |
| --- | --- | --- | --- | --- |
| ε = 1/4, 66/25 | 1.1e-6 | 6.2e-8 | 4.0e-8 | 24.6 |
| A only, C_H | 3.1e-6 | 1.7e-7 | 1.1e-7 | 23.1 |

**Answer.**

- **Exactness is not required.** About 23–25 bits per datum suffice, and any rigorous method meeting that precision would do. Mathematically, the margin is stable under perturbations of the O5 data at about the 1e-7 relative level.
- **The enclosure route does not avoid the binding work.** The literal integrals are defined through the seed, and the only source of their values is contracting the seed with the fixed operators. An enclosure replaces `rowPair = N·poly` by `|rowPair − N·poly| ≤ δ`. That needs the same contractions at the same fixtures.
- **Enclosures are not cheaper per operation.** The O5 inputs are small exact integers: seed coefficients |c| ≤ 84, Gaussian-integer modes and operators. In the kernel, fixed-point integer arithmetic with error terms is no cheaper than mod-p or exact integer arithmetic. Floats are not kernel-checkable, and `native_decide` is excluded.
- **Where enclosures do help.** In integration, enclosures are the standard tool, but BV already integrates exactly (Q). The cost sits in the binding.

**Precision is not the bottleneck; the number of relations is.**

## 3. Cheaper certificates tested and rejected (negative results)

1. **Seed truncation.** This would bound A(ψ) through the seminorms √A and √M by Minkowski, with ψ = ψ′ + δ and only ψ′ needing O5. The integer seed has 19,136 Fock states and only 21 distinct |c|² values (orbit-equal magnitudes forced by invariance). Keeping 1 − 10⁻⁴ of the norm needs 18,935 states; keeping 1 − 10⁻² needs 14,894. **No useful sparsification.**
2. **Section dropping, with Minkowski accounting.** Single sections carry energy between 1.44·A and 2,672·A; the cheapest one- or two-section drop has energy 0.88·A. The best Minkowski floor among all one- and two-section drops is −4.76: none is positive. **The small energy exists only through cross-section cancellation.**
3. **Family dropping or crude bounds on one family.** The smallest family, t, is 13.2% of A, against a 1.1% slack. Cauchy–Schwarz bounds on cross families lose factors of order κ. **Rejected.**
4. **Fewer fixtures through enclosure.** A single linear functional of a polynomial in an n-dimensional space needs the evaluation functionals to span it. Fewer points could only be combined with a priori norm bounds on the undetermined part, and the cancellation above makes such bounds useless. **Rejected.**
5. **Positive-form reorganization.** Compute the charge output Qψ first; then A = ‖|x|Qψ‖², and Minkowski would need only about 0.6% relative accuracy on Qψ. But Qψ = Dψ + Vψ cancels at amplitude level by a factor of about 30. Its norm still needs the Gram of the output vectors, so the same contraction set returns. **No cost saving** (A, with the C magnitudes above).

## 4. Error sources, dependencies and assumptions

| Source | Status | Bound needed |
| --- | --- | --- |
| O5 data (7 families × section pairs × fixtures) | A+C exact (multi-prime CRT); native open | ~1e-7 relative per datum, or exact |
| Polynomial support and degree (which monomials can appear) | A (covariance argument, Dec 18 class) | exact; enclosures do not help |
| Fixture designs (full rank) | C (exact ranks over ℚ) | exact |
| Gaussian moments, orientation integrals | Q (BV), exact | none |
| Common scale N (and π^{27/2}, √b factors) | cancels in the homogeneous ratio | none |
| Hardy constant | Q: C_H < 66/25; exact value (36+8√14)/25 | none |
| H term | eliminated by ε → 0 (L) | none |
| Signed cancellation | measured, κ ≈ 2·10³–6·10⁴ | per-term precision ÷ κ |
| Mass lower bound | κ ≈ 26 (section pairs) | ~2e-4 per pair |

**Assumptions not made.**

- No per-term-to-total error transfer without absolute sums; the κ values are those absolute sums.
- No independence or cancellation of errors between terms.
- No claim that the frozen reconstruction is native: all margins are C on frozen values until O5 is native.

## 5. Reuse of qualified and local mathematics

| Item | Status | Use |
| --- | --- | --- |
| G18HBD68E, BS, BT, G18HBD35, BU | Q | Reused directly at general ε by the new candidate |
| BV local margin | Q | Exact assembly of mass, H, aux; no enclosure needed there |
| B1 (adapted-mode CAR and commutators) | L | Foundation for any native O5 route, exact or enclosed |
| Seed uniqueness (F_p elimination) | C | Smallest sufficient theorem for characterizing the seed |
| Dec 18 invariant class (236 coefficients, 706 checks) | C | Reduces counts, not costs |

None of these removes the per-fixture contraction cost.

## 6. Independent audit of the modular rank-lifting arguments

Script: [`audit_modular_rank_lifting.py`](local-exact/o5_singlet_reduction/audit_modular_rank_lifting.py). Evidence: [result](local-exact/o5_singlet_reduction/audit_modular_rank_lifting_result.json).

**Ring map.**

- p = 2147483497 is prime (deterministic Miller–Rabin) and p ≡ 1 (mod 8).
- i_p² = −1 and r_p² = 2, so ℤ[i,√2,½] → F_p is a ring homomorphism.
- Conjugates are mapped through φ∘conj (`ubar` uses `(a, −b)` before `to_p`), not by "conjugating" residues. This is correct.

**Seed uniqueness, dim ≤ 1.**

- *Equations are valid consequences (A).* Invariance gives annihilation by so(9) ⊕ so(3) and zero torus weight. The adapted modes are weight vectors; the script checks the torus generators are diagonal. Each generator therefore splits into weight-shift components X_α. Since X·v = Σ_α X_α·v has its components in distinct weight spaces, each X_α·v = 0.
  - The zero shift is discarded. Discarding equations only weakens the bound, so this is sound.
  - If two true weights coincided mod p, the merged rows would still be valid, since output basis states differ.
- *Zero-weight set (A).* True zero weights are 0 mod p. Extra states (false zeros) would only add unknowns, and the bound would remain valid.
- *Union-find soundness (A).* The invariant is "every solution has c_j = ratio_j·c_root(j), and c = 0 on dead roots". A row with one live root kills that root; a row with two live roots merges them with ratio −a₁/a₂. Each step preserves the invariant. The solution space therefore has dimension ≤ the number of live roots, which is 1.
  - This argument does not need the used rows to be a triangular submatrix.
  - The path-compressed ratio products were checked by hand.
- *Fock model faithfulness (C).*
  - The mod-p Majorana expansion ψ_x = Σ b[P][x] a_P + b̄[P][x] a_P† satisfies the CAR {ψ_x, ψ_y} = c·δ_xy exactly, over all 48×48 entries, with c ≠ 0.
  - An independently written single-state Fock application verifies [G(X), G(Y)] = κ·G([X,Y]) with one global κ = 4 = 2c. The check covers all 741 pairs of the 39 antisymmetrized generators on 3 random basis states each: 2,223 checks, 751 of them nonzero, all passing.
  - Any CAR representation on the 2²⁴ Fock space is equivalent to the standard one (uniqueness of the irreducible Cl(48) module, A), so invariant dimensions agree.
- *Remaining gap (A).* The generators must be the ones Lean's `pairedRotationHaarProjection` and gauge action use. That identification belongs to the formalization, as in B1.

**Cyclic dimension ≥ 151 at (1,2,3).**

- *Correction.* The docstring of `hankel_rank_123.py` calls H "the image of the Krylov Gram". That holds only if Z is Hermitian for the weighted form. The audit finds Z **not** real-W-symmetric mod p (236,672 of 295,840 entries violate w_i Z_ij = w_j Z_ji). Z may still be Hermitian through its complex entries; this was not tested.
- *Why the conclusion stands.* The bound does not need Hermiticity. With m_n = ⟨s, Zⁿ s⟩, we have H = Aᴴ W B, where B = [s, Zs, …, Z^{N−1}s]. So rank_ℂ H ≤ rank B ≤ the cyclic dimension.
- *Modular step.* H mod p equals λμ·φ(H_exact):
  - λ, μ ≠ 0 are the scales of the two null vectors. Nullity is 1 in each embedding, and φ(s), φ′(s) are solutions of the mod-p system.
  - The weights α! are nonzero mod p; this was checked.
  - Int64 hi/lo splitting cannot overflow at these row sizes.
- *Result.* rank_p = 151 gives cyclic dimension ≥ 151. With the exact upper bound from the review, the dimension is 151.
- The script is left unchanged (receipt hashes); this memo records the correction.

## 7. Cost estimates (no new substantial kernel experiment)

| Route | Kernel cost | Formalization cost |
| --- | --- | --- |
| Exact O5, current model, mod p (S3\|S3 pilot extrapolation) | ~9 h per fixture for mass; ~10²–10³ kernel-hours for all families | Fixture generators exist; adapted-basis library (B1, L) |
| Exact over ℤ instead of mod p | ~1–3× mod p (moderate integers), or K primes plus a proved magnitude bound | Small (Cauchy–Schwarz magnitude lemma) |
| Enclosed O5 data | ≥ exact cost: same contractions, error terms added | Error-propagation lemmas (~150–300 lines) on top |
| A-only endpoint | done: 27 s plus 36 s against the BU closure | done (L) |
| Integration side | 0 (BV, Q) | 0 |

The one lever that changes the dominant term is **kernel throughput per multiply-add**, about 0.13–0.9 ms in the pilot.

- **Hypothesis (H).** Kernel `Nat` arithmetic is GMP-accelerated. Packing residue vectors into big naturals (Kronecker substitution) could reduce per-operation kernel overhead when packed vectors are reused, as in sparse matrix–vector products with a fixed operator. Packing costs per-element kernel steps itself, so the gain is not established.
- **Proposed bounded micro-benchmark, not run.**
  - Budget: ≤ 15 min and ≤ 4 GB.
  - Task: one packed dot product of length 10⁴ and one packed sparse product of the S3|S3 sector-2 operator, both against the pilot rate.
  - Decision rule: continue only if the per-multiply-add cost improves by at least 100×.
- Degenerate-fixture designs (001, 011, 111, triangular) remain the other measurable lever.

## 8. When the enclosure route is insufficient, and when it would help

The route is insufficient when any of the following holds; all currently hold.

- The binding (seed contraction) dominates the cost and its inputs are exact small integers.
- The certified quantity is a small residual of terms that cancel heavily (κ ≫ 1/slack).
- No positive decomposition, sparse approximant or droppable component exists.

The route would help in these cases:

- **Irrational or huge exact data.** If the inputs were irrational or exact values were huge, enclosures would bound size growth.
- **A positive decomposition without cancellation.** If the energy were a sum of nonnegative terms, crude bounds on small terms would suffice.
- **A cheap approximant.** If some ψ′ approximated ψ in the energy seminorm to about 0.6%, only ψ′ would need binding, and the error term could be bounded crudely. ψ′ need not be invariant.
- **A larger-margin trial.** A different trial with a larger margin would relax κ/f. That requires new trial analysis.

## 9. RI connection

Structural possibility, task-relative compression, relational determination and computational accessibility are distinct properties. Complete relational determination does not necessarily imply affordable computational recovery.

- **Structural possibility.** The margin holds with 1.2% slack and is stable under about 1e-7 perturbations of the O5 data.
- **Task-relative compression.** The decision needs one scalar inequality. H drops out, and exact values of the O5 data are unnecessary, so the statement is compressed.
- **Relational determination.** The scalar is fully determined by the seed and the operators, but only relationally. Every family, section pair and seed state matters at the 1e-7 level.
- **Computational accessibility.** Relaxing precision does not make the data accessible, because the cost lies in the number of relations, not in their precision.

## Files

- `local-exact/candidates/BFSSFixed52AuxMarginEndpoint.lean` and `.receipt.json` (L)
- `local-exact/enclosure_route/family_breakdown.py`, `family_breakdown.json` (C)
- `local-exact/enclosure_route/precision_budget.py`, `precision_budget.json` (C)
- `local-exact/o5_singlet_reduction/audit_modular_rank_lifting.py`, `_result.json` (C)

The pinned reconstruction input (`reconstruction_13fit_2hold.json`, blob aef623ab) is not in the working tree. `family_breakdown.py` takes its directory as an argument and checks blob pins. It was run on the restored November 28 archive copy.
