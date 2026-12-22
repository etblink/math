# FIXED52 reusable techniques and obstructions (2026-12-21)

These are techniques and negative results from the FIXED52 native-O5 scoping that are worth reusing elsewhere. Each entry gives its evidence label, where it applies, where it fails, and its source. None is a qualification claim.

## T1. Lane-packed integer arithmetic in the Lean kernel (C, measured)

**Idea.** Kernel `Nat` arithmetic is GMP-accelerated, but each kernel reduction step has a fixed overhead of about 0.1–0.5 ms. Pack the j-th entries of K independent vectors into one natural number, using K lanes of W bits: X_j = Σ_k x_j^{(k)}·2^{Wk}. One traversal of a sparse operator then serves all K vectors, since scalar × packed and packed + packed act lane by lane as long as lanes do not overflow.

**Measured** (S3|S3 sector-2 model operator, 400 rows, 7,105 nonzeros, mod p = 2147483497; stock `leanchecker` replay time):

| Lanes K | Gain, unreduced | Gain, with per-lane reduction mod p |
| --- | --- | --- |
| 16 | 18.9× | 14.2× |
| 64 | 66.1× | 43.6× |

- Reduction cost was about 0.06 ms per lane op.
- Saturation model (H): the gain is K·b/(a + r·K), where b is the baseline cost per row (8 ms) and a is the accumulation cost per row (about 7.8 ms). With per-lane reduction it saturates near b/r ≈ 130×.

**Rules.**
- Lane width W > log₂(max row nnz · (p − 1)²). 68 bits were needed here.
- Reduce only when lane growth forces it. Unreduced exact-integer lanes grow by about log₂(row norm) bits per product. Characteristic 0 needs no CRT, at the price of growth.
- Signed values: split into positive and negative parts (four products for a bilinear form); no borrows. Verified, including a rejected negative control.
- Input must be pre-packed or packed in the kernel. In-kernel packing costs one step per element. Kronecker packing of a single dot product therefore gains **1×** once packing is counted.
- Input elaboration in the front end costs about 1–2 ms per element, for both trees and hex literals. This bounds every design at this scale.

**Use when:** at least 100 vectors share one operator sequence, for example Krylov runs from many start vectors, many right-hand sides, or batched Gram rows.

**Not useful when:** vectors are processed one at a time, as in a sequential Krylov chain from one vector, or operators differ per vector.

**Source:** `research/computational/python-first-20261124/bfss-physical-implication/local-exact/packed_kernel_benchmark/` (generator, runner, `results/`), and memo `FIXED52_PACKED_BENCHMARK_AND_STRUCTURAL_INQUIRIES_2026_12_21.md` §2.

## T2. Exact rank obstructions for degenerate evaluation points (C exact, A explanation)

**Setting.** Polynomial identities in the invariants s, u, v of g = (d₀², d₁², d₂²), of weighted degree n, are identified from values at fixtures d. Tensor kinds also carry a factor z^j = g_k^j with j ≤ 2.

**Obstructions.**
- *Two equal values (the Δ = 0 locus).* Every polynomial divisible by the discriminant Δ (weighted degree 6) vanishes there.
- *A zero value (v = 0).* Every multiple of v (degree 3) vanishes there.
- *Both kinds of degenerate point together.* Multiples of Δ·v (degree 9) vanish on all of them. So scalar kinds with n ≥ 9 are never identified by degenerate fixtures alone.
- *Tensor kinds at repeated points.* The rows for I, G and G² become dependent, because G has two distinct eigenvalues.

**Measured over fixtures with digits 0–12:**
- With degenerate fixtures only, 18:scalar reaches rank 11/12, 14:tensor 19/20, 16:tensor 23/25 and 18:tensor 26/30. Every other kind is identified.
- With every cheap fixture (a zero, or all three values equal), these expensive fixtures are still needed:

| Kind | 10s | 12s | 14s | 16s | 18s | 8t–18t |
| --- | --- | --- | --- | --- | --- | --- |
| Expensive fixtures | 1 | 2 | 3 | 4 | 6 | 1, 1, 2, 3, 4, 6 (lower bound 5) |

**Cost proxy:** the cyclic dimension of the seed is 9–25 at cheap fixtures, 139 with two equal nonzero values, and 151 at generic fixtures.

**Reuse:** any fixture-based identification of invariant polynomials. Never assume that a cheaper fixture class preserves identifiability; compute the restricted rank exactly.

**Source:** `.../local-exact/degenerate_fixtures/` (`degenerate_design_ranks.py`, `cheap_class_designs.py`, `degenerate_cost_proxy.py`).

## T3. Reflective elimination certificates over ZMod p (L pilot)

**Idea.** Record a union-find elimination as *facts*: sparse forms f = α·row + Σ μ_i·f_i over earlier facts. Prove one general soundness theorem (`check_sound`: if every row vanishes, every fact vanishes). Then check each concrete certificate by `decide +kernel`, without `native_decide`.

**Measured:** about 8 ms per fact, near-linear, at a peak of 1.7 GB, for prefixes of 4,000 and 8,000 facts.

**Reuse:** any exact rank or dimension upper bound over a finite field, such as invariant counting or identifiability certificates. Lifting to characteristic 0 needs a separate determinant (minor) argument.

**Source:** `.../local-exact/seed_elimination_pilot/` (`SeedElimChecker.lean`, `pilot_receipt.json`).

## N1. Negative results recorded with these techniques

- **Enclosure.** Enclosures do not reduce O5 cost: precision is not the bottleneck.
- **Truncation and dropping.** Seed truncation, section dropping and family dropping all fail.
- **Cancellation.** The cancellations are contingent on the coefficients: the frozen trial is the Rayleigh minimizer.
- **Witness support.** No witness with fewer than 16 sections, or with lower maximal degree, certifies the margin. No family form is negative semidefinite.

**Sources:** memos `FIXED52_ENCLOSURE_ROUTE_SCOPING_2026_12_21.md`, `FIXED52_PACKED_BENCHMARK_AND_STRUCTURAL_INQUIRIES_2026_12_21.md` and `FIXED52_SEED_PILOT_VARIATIONAL_AND_DECISION_SUFFICIENCY_2026_12_21.md`.
