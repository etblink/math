# Bounded S3|S3 kernel pilot at (1,2,3), and response to the independent B1/expectation review (2026-12-21, night)

Evidence labels used here:
- **C (exact mod p)**: the Python precheck and the Hankel rank.
- **Local Lean kernel check**: plain `lean` with `decide +kernel`; no `native_decide`, no Mathlib; *not* `leanchecker`-replayed. This is a cost measurement, not a qualification.

No change to O5's status (A+C), and no CI.

Files are in `local-exact/s3s3_kernel_pilot/`; the receipt is `s3s3_pilot_receipt.json`.

## 1. What was checked

**Exact precheck (C)** (`precheck_s3s3.py`):
- **Data.** The model seed s mod p comes from the standard embedding (i ↦ i_p). s̄, the image of conj(s), comes from the conjugate embedding (i ↦ −i_p). Both are null vectors of the exact uniqueness system, each up to its own scale.
- **Check.** With Z = Σ_a d_a K_{a,a} as an exact model derivation mod p:

  B(s̄, Z⁶ s) = 8 · c_{S3|S3} · B(s̄, s) (mod p),

  where B is the α!-weighted pairing and c_{S3|S3} is the **native exact** value at (1, 2, 3) (`mass_exact_123.json`). It holds. The ratio is independent of both scales.
- **Upgrade.** This raises the model reproduction of a native mass entry from floating point to exact (mod p).

**Lean kernel check.** Z is block-diagonal by sector, so the entry splits as Σ_k B(s̄_k, Z_k⁶ s_k). For each nontrivial sector:
- Six checkpoint steps Z Y_{j−1} = Y_j. Each step is one theorem per row group, comparing the computed rows with rows read from the next checkpoint tree.
- One theorem each for the pairings `norm_value` and `s3s3_value`.
- Data: vectors as balanced trees of 64-slot leaves; Z as row-major sparse chunks.

The per-sector values sum to the target, as the precheck asserts.

| sector | dim | nnz | theorems | kernel seconds | peak memory |
|---|---|---|---|---|---|
| 1 | 126 | 1,120 | 32 | 4 | 0.48 GB |
| 2 | 3,060 | 54,400 | 200 | 235 | 1.06 GB |
| 3 | 8,855 | 184,800 | 368 | 1,031 | 1.87 GB |
| 4 | 3,060 | 54,400 | 194 | 235 | 1.05 GB |
| 5 | 126 | 1,120 | 32 | 2 | ≈ 0 |
| **total** | | 296,000 | 826 | **1,507 s ≈ 25 min** | **1.9 GB** |

Sectors 0 and 6 are one-dimensional with Z = 0.

The budget was 2 h of engineering, 75 min of kernel wall time, 10 GB of memory, sequential processes. It was respected: about 40 min of kernel time in total, including failed designs.

## 2. Negative knowledge from the design iterations (kernel behaviour)

1. **Whole-vector shifts.** Coordinate lookups by shifting one packed vector create large intermediate numbers that the kernel retains. Sector 3 was killed for memory.
2. **Lazy nesting.** A nested z(z(…)) term is evaluated lazily, and the evaluations are retained. Constructing an input tree with `build` inside the term rebuilds it on every lookup.
3. **Deep recursion.** Structural recursion of depth ≈ 9,000 (compiled through `brecOn`) grows memory with depth: 2.6 GB for one 8,855-step pairing.
4. **Memory accumulates within a single declaration.** One 185k-nonzero step stated as one theorem needs more than 10 GB; as 61 row-group theorems it needs 1.5 GB.

**Working rules:**
- literal input trees;
- recursion depth at most about 150;
- one declaration per row group;
- checkpoints between steps.

**Rates.**
- About 0.9 ms per matrix multiply-add in the grouped design (sector 3).
- About 0.13 ms when a whole step fits one declaration (sector 2, v1).
- Both are well below the 1–8 ms of the earlier toy benchmark, which measured literal decoding rather than structured work.

That benchmark is **not** a universal lower bound, as the review notes.

## 3. Does the measured cost support a scalable qualification strategy?

**One entry at one fixture:** about 25 kernel-minutes and 2 GB. That is feasible.

**Extrapolation for the mass family at one fixture.**
- About 130 operator applications against 6 here, including the Φ₀ and H₀ constructions. That is roughly 130/6 × 25 min ≈ 9 h.
- Up to 10 fixtures per entry class (invariant design) makes it about 90 kernel-hours for mass mod p.

**Two multipliers make it worse:**
- characteristic-0 or multi-prime (CRT, about 7 primes) arithmetic instead of a single prime;
- τ and β need the vector sector, with about 193k states.

The seven families then reach the order of 10²–10³ kernel-hours. This is **not** a scalable qualification strategy as it stands, so I am **not** extending to three fixtures.

**What would change the verdict** (measurable, in order of expected leverage):
1. **Kernel engineering.** The single-declaration rate was 7× faster. With memory control (finer data layout, sharing), roughly 5× is plausible.
2. **Fixture design.** The review notes that 001, 011 and 111 already give a triangular design (determinant 2) for S3|S3. Degenerate fixtures have much smaller cyclic spaces (9 and 15 against 151) and sparser operators. Whether full-rank designs for every entry class exist using mostly degenerate or v = 0 fixtures is an open, exactly checkable question.
3. **Characteristic 0 versus CRT.** Measure the exact cost of bounded-height ℚ(i, √2) arithmetic against several primes.
4. **A different proof of the margin.** The review points to the existing [error-budget memo](FIXED52_ENDPOINT_ERROR_BUDGET_2026_12_19.md): prove the literal margin inequality by enclosures instead of the seven exact identities. This could bypass exact O5 discharge. It is an owner-level strategic question, and its scoping should precede any large L5 formalization.

## 4. Response to the independent review (commit 27e5b357)

1. **B1.** The independent finite reproduction (31,104 component identities; agreement with `Htab`/`Ttab` and all H6 entries) is preserved there. B1 stays **L**, not Q, and binds no vacuum, Fock module or seed yet. The normalization point (N H = H* N with N = diag(8, 16)) is noted for the next proofs.
2. **so(48).** The exact F₁₀₀₉ Pauli-block closure makes 1,128 exact; my SVD was exploratory. I accept the correction: Lie generation does **not** imply that no smaller expectation computation exists. The [pilot memo](FIXED52_O5_ALGEBRAIC_EXPECTATION_PILOT_2026_12_21.md) §1 wording is corrected.
3. **Character count.** The review's exact Weyl-multiplicity computation (dim of invariants = 1) independently confirms the character route, conditional on standard theory. Since then, the [direct elimination certificate](FIXED52_SEED_UNIQUENESS_SCOPING_AND_CLOSURE_2026_12_21.md) gives the upper bound by exact computation plus rank lifting, with no representation theory, and a 30,895-nonzero certificate. The review's caution about "large direct rank certificates" predates it; this certificate is small. Both routes are kept.
4. **Spectral 151.** The review's exact characteristic polynomial, det(t − H6(d)) = [t³ − 4(d₀² + d₁² + d₂²)t − 16 d₀d₁d₂]², explains 151 as an upper bound. It rightly flagged my seed-support claim as floating-point only. **Now exact** (`hankel_rank_123.py`): the F_p rank of the Hankel matrix H_ij = B(s̄, Z^(i+j) s) is 150, 151 and 151 at sizes 150, 151 and 152. So the cyclic dimension is ≥ 151, hence **exactly 151** at (1, 2, 3).
5. **The S3|S3 polynomial and the degenerate design** (001, 011, 111) are recorded as the natural next pilot fixtures if one is wanted (§3 item 2).

## 5. Bearing on Relational Intelligence (example only)

The pilot measures **computational accessibility** directly. The relations (invariance, adjointness, and the unique invariant line) give complete **relational determination** and strong **structural compression** (236 numbers; one line). Accessing one of those numbers in a trusted checker still costs about 25 minutes and 826 theorems. The three notions should not be conflated.
