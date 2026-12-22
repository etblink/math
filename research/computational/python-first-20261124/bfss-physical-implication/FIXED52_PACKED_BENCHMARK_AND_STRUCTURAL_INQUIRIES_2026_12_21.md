# FIXED52: packed-integer benchmark and structural inquiries (2026-12-21, late)

December 21, 2026 Pacific. Owner request of 20:32, items A–F. Evidence labels: **Q** CI-qualified, **L** local strict Lean replay, **A** analytical, **C** computation (exact unless marked float), **H** hypothesis. Nothing new here is Q. Mathematical qualification implies nothing physical.

No full O5 computation was undertaken. The benchmark stayed inside its authorization: 626 s of the 900 s budget including calibration, and a peak RSS of 1.66 GB against the 4 GB limit.

## Summary

| Item | Finding | Label |
| --- | --- | --- |
| A | BX qualification package prepared (contract, qualifier, workflow). Local preflight and build modes pass. Not dispatched. | L |
| B | **The 100× threshold was not met.** Including packing, Kronecker packing gains ~1×. Lane packing of K mat-vecs gains 19× (K = 16) and 66× (K = 64) unreduced, and 14× and 44× with per-lane reduction mod p. | C (measured) |
| C | **The cancellations are coefficient-contingent, not structural.** No pairwise identity, no exact relation among family forms, and generic coefficients give A/M ≈ 340 with no cancellation. The frozen trial is the Rayleigh-quotient minimizer of A/M over the 16-section span. | C |
| D | Fully degenerate designs cannot identify the top-degree kinds. Using every cheap fixture, the families still need 3–6 expensive fixtures each, against 7 now. That is about 37% fewer expensive evaluations, not orders of magnitude. | C (exact ranks) |
| E | The uniqueness certificate holds with **only Lean's 8 star-plane generators plus colour** (dim ≤ 1). The correspondence reduces to finite generator and mode identities. Remaining Lean obligations are listed in §5. | C, A |

## 1. A: qualification package for the A-only endpoint

[Contract](FIXED52_BX_AUX_ENDPOINT_CONTRACT_2026_12_21.md), [qualifier](local-exact/qualify_fixed52_bx_aux_endpoint.py), [workflow](../../../../.github/workflows/bfss-fixed52-bx-aux-endpoint-strict.yml); pushed at `75b0d1ef1`. The package is separate from O5: one module, whose only import is BU's qualified consumer.

- **Reuse.** BW's `oai` and `restore` modes are reused unchanged and pinned by blob.
- **Local run.** The qualifier's `preflight` and `build` passed locally against the restored BU closure. The `.olean` is byte-identical to the standalone replay (`357632fe…`). All five roots use only the standard axioms.
- **Dispatch.** Awaits the owner's review of the contract.

## 2. B: packed-integer kernel micro-benchmark

Sources: [generator](local-exact/packed_kernel_benchmark/gen_bench.py) and [runner](local-exact/packed_kernel_benchmark/run_bench.py). The runner enforces the time budget and a 4 GiB RSS watchdog over the process tree; `ulimit -v` cannot be used because Lean fails to create threads under it.

Results: [runs](local-exact/packed_kernel_benchmark/results/runs.json), [summary](local-exact/packed_kernel_benchmark/results/summary.json), [expected values and source hashes](local-exact/packed_kernel_benchmark/results/expected_full.json).

**Setup.**

- Core Lean 4.34.1 only (no Mathlib). Statements are proved with `decide +kernel`.
- **Kernel time** is the stock `leanchecker` replay time of the test module minus that of the identical data-only module. **Front-end time** is the `lean` elaboration time.
- **Data.**
  - Dot products: random residues mod p = 2147483497, n = 10⁴.
  - Signed exact dot products: entries in [−2³⁰, 2³⁰).
  - Sparse mat-vec: the exact S3|S3 sector-2 model operator mod p, a 400-row block of 3,060 columns (7,105 nonzeros, at most 25 per row). The full sector took 134 s of front-end time just to elaborate the data (calibration).

| Test | Kernel s | Comparison |
| --- | --- | --- |
| Unpacked dot, 10⁴ multiply-adds mod p | 2.22 | 0.22 ms per multiply-add (pilot: 0.13–0.9) |
| Kronecker dot including in-kernel packing of both vectors | 2.21 | **1.0×**: packing costs as much as the dot product |
| Kronecker dot on pre-packed literals | ≤ 0.11 (resolution) | ≥ 20× on kernel time, but the two 800-kbit hex literals cost 41 s of front-end time |
| Unpacked sparse mat-vec, 7,105 multiply-adds, tree-indexed lookups | 3.22 | 0.45 ms per multiply-add |
| 16 lanes per entry (one traversal serves 16 vectors), unreduced | 2.72 | 18.9× |
| 16 lanes, with per-lane reduction mod p | 3.62 | 14.2× |
| 64 lanes, unreduced | 3.12 | 66.1× |
| 64 lanes, with per-lane reduction | 4.73 | 43.6× |
| Signed exact dot, Int leaves (baseline) | 4.22 total | — |
| Signed exact dot, 4-product positive/negative Kronecker | 4.12 total | 1.0× |

**Correctness.**

- Every positive statement was verified by the kernel against independently computed values.
- Signed arithmetic uses a split into positive and negative parts, with no borrows. It reproduced the exact signed value at n = 10³ and n = 10⁴.
- A negative control (the true value plus 1) was rejected by `decide`.

**Coefficient growth.**

- Kronecker slots need log₂(n·p²) < 80 bits.
- Lanes need log₂(max row nnz·p²) < 68 bits; the largest used was 66.
- Without reduction, lane widths grow about 36 bits per mat-vec. Exact integer lanes (characteristic 0, no CRT) would need widths of order 10⁴ bits after about 300 Krylov steps.

**Kernel verification overhead.** `leanchecker` replay of the data definitions alone took 0.4–0.6 s for every module. Big literals cost the kernel nothing, but the **front end** spends about 1–2 ms per input element on both tree terms and hex literals. That is more than the kernel's per-operation cost. Any design at this scale is also bounded by input encoding.

**Decision against the 100× rule.**

- Not met, so no expansion.
- With per-step reduction the gain saturates near 8 ms per row ÷ 0.06 ms per lane ≈ 130×. This model (H) predicts ≥ 100× only for K ≳ 600 vectors sharing one operator.
- Unreduced lanes extrapolate to ≥ 100× at K ≳ 100 (H). That requires that many independent vectors to traverse the same operator sequence together.
- The O5 workload does not obviously provide them. Each fixture has its own Z(d), and a Krylov chain is sequential; per fixture only the 16 sections and 12 cores share an operator.
- Kronecker packing of a single dot product gives nothing once packing is counted.

**Negative results preserved.**

- Single-vector packing gains nothing.
- Packed literals move the cost into the front end.
- Lane gains are real but below the threshold at the vector counts the workload supplies.

## 3. C: are the cancellations structural?

Script: [`cancellation_structure.py`](local-exact/enclosure_route/cancellation_structure.py); result: [`cancellation_structure.json`](local-exact/enclosure_route/cancellation_structure.json). The 16 homogeneous sections ψ_l (width × degree) of the frozen trial are used as a basis.

1. **No pairwise identity (C, exact).** For each section pair, ρ(l,r) = |Σ_f c_f| / Σ_f |c_f|. Over the 256 pairs, its median is 0.94 for A and 0.93 for H; only 2 of 256 pairs fall below 0.1 for A. An identity among families that held for every pair of invariant sections, as a Ward identity from J = 0 or G = 0 would, would make ρ small everywhere.
2. **No linear relation among family forms (C, exact).** The 7 family bilinear forms for A (4 for H), as 16×16 rational matrices, have full rank 7 (4), symmetrized or not. No coefficient-independent linear identity among the families exists on this span.
3. **Generic coefficients remove the cancellation (C, float).** Over 200 Gaussian-random section weights, the median A/M is 340 and the minimum 23.3; none fall below 25/66. The median κ_family is 1.65 and the median κ_pair 5.9, against 2,031 and 35,720 for the frozen trial.
4. **The frozen trial is the variational minimizer (C, float).** The pencil (A, M) has generalized eigenvalues from 0.37448782711609 up to 1,068, with the second at 45.5. The frozen ratio is 0.37448782711581, and its overlap with the minimizing eigenvector is 1.0 to double precision.
5. **Coefficient sensitivity (C, float).** Perturbing the section weights by a relative σ = 10⁻³ keeps the margin in 93% of draws; σ = 10⁻² loses it in every draw.

**Answer.**

- The cancellations are **contingent on the particular coefficients**. They are the signature of an extremal eigenvector of a well-separated positive pencil: the trial was optimized into the near-null direction of the energy form relative to the mass form.
- Structural facts are present but do not produce the cancellation:
  - positivity of A, H and M (smallest eigenvalues 1.3·10⁻² A, 1.6·10⁻² H and 2.1·10⁻⁵ M relative to the totals);
  - the invariance already used to build the sections;
  - the supersymmetry relation Σ_α‖Q_αψ‖² = 16⟨ψ,Hψ⟩ on gauge-invariant ψ (A).
- In physical terms (A), the near-cancellation is between positive bosonic kinetic and potential energy and the negative fermionic Yukawa term. Making it exact is the content of the zero-energy question itself, so symmetry alone cannot supply it before the contractions are evaluated.
- **Difference from the charge-output inquiry.** That inquiry reorganized the *same* contractions, computing Qψ first, and asked whether precision demands fall. This one asks whether any identity holds *independently of the coefficients*. It found none at the family, pair or span level.
- **What the result does give.** The margin is equivalent to an extremal-eigenvalue statement, λ_min(A, M) < 25/66 on a 16-dimensional span. A certificate still needs the full A and M on that span, so no cost is saved; the statement is sharper.

## 4. D: degenerate fixtures

Scripts:

- [`degenerate_design_ranks.py`](local-exact/degenerate_fixtures/degenerate_design_ranks.py): exact ranks over ℚ, fixtures with digits 0–12;
- [`degenerate_cost_proxy.py`](local-exact/degenerate_fixtures/degenerate_cost_proxy.py): model operator nnz and cyclic dimension, exact mod p;
- [`cheap_class_designs.py`](local-exact/degenerate_fixtures/cheap_class_designs.py).

**Cost proxy (C).** The model operator Z(d) has 295,840 nonzeros at generic d. Zeros in d remove terms; repeated values do not.

| Fixture | 001 | 011 | 012 | 111 | 112 | 122 | 123 | 134 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| nnz Z(d) | 118,336 | 236,672 | 236,672 | 295,840 | 295,840 | 295,840 | 295,840 | 295,840 |
| Cyclic dimension of the seed | 9 | 15 | 17 | 25 | 139 | 139 | 151 | 151 |

Fixtures with a zero, or with all three values equal, are cheap. Two equal nonzero values are nearly generic. The value 151 at (1,2,3) reproduces the earlier exact result.

**Identifiability (C, exact over ℚ).**

- **Degenerate only.** The design kinds 18:scalar (rank 11 of 12), 14:tensor (19/20), 16:tensor (23/25) and 18:tensor (26/30) are **not** identifiable from degenerate fixtures, however many are used.
  - For scalars, the analytic reading (A) matches the measured ranks:
    - polynomials vanishing on the degenerate locus are multiples of Δ (degree 6) for repeated points;
    - of v (degree 3) for zero points;
    - of Δ·v (degree 9) on the union;
    - the measured scalar deficiency first appears at n = 9.
  - On repeated points, the tensor rows (I, G, G²) lose independence.
- **All cheap fixtures used.** Each kind still needs this many expensive fixtures (greedy count; tensor lower bound in parentheses):

| Kind | 10s | 12s | 14s | 16s | 18s | 8t | 10t | 12t | 14t | 16t | 18t |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Expensive fixtures | 1 | 2 | 3 | 4 | 6 | 1 | 1 | 2 | 3 | 4 | 6 (lower bound 5) |

- **Per family**, by its highest kind:

| Family | mass | y | v | τ | β | ν | t |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Expensive fixtures | 4 | 4 | 6 | 3 | 4 | 4 | 5–6 |

  The current design uses 7 expensive fixtures for every family. The saving is about 37% of expensive fixture–family evaluations (49 → 31). The cheap fixtures are additionally small (cyclic dimension ≤ 25), which favours an exact reduced Krylov representation there.

**Answer.** Degenerate fixtures alone are insufficient: identifiability fails exactly at the highest-degree kinds. A hybrid design reduces the expensive work by about a third, not by orders of magnitude. The 18:tensor greedy count of 6 against a lower bound of 5 remains open.

## 5. E: computational generators and Lean's actions

**What Lean uses (read from source).**

- `pairedRotationHaarProjection` averages `pairedRotationAction` over the compact paired rotation group, acting jointly on bosons and the Fock space.
- Its Fock part is `planeFiber M i t = exp(t·planeK M i)`, with `planeK M i = originalSource48BivectorK (planeMatrix M i)`.
- `planeMatrix` repeats `sourceSpinPlaneGenerator i 8` on each colour through `pairedLabelEquiv`. These are the **eight star planes (i, 8)**.

**What is already qualified for the seed.**

- AJ: the literal seed is nonzero and annihilated by each `planeK M i` (run 48645709860).
- AK: it is fixed by `planeUnitary` for every real t.
- AL: Haar fixedness of the normalized trial.

**New result (C, exact mod p).** [`uniqueness_star_planes_fp.py`](local-exact/o5_singlet_reduction/uniqueness_star_planes_fp.py) reruns the exact elimination with only the 8 star-plane bilinears Γ_iΓ_8 and the 3 colour bilinears, in place of all 36 + 3 generators. Its result: 14,288 zero-weight states, 272,144 equations, 14,287 elimination steps (32,911 nonzeros), **one free coefficient**. So dim ≤ 1 follows from exactly the generator set Lean uses. No Lie-closure theorem is needed.

**Obligations that remain (A), so that "Lean-annihilated ⇒ multiple of the seed" can be stated in Lean.** All are finite and checkable.

1. **Gamma tables.** `pairedAlgebraData` gamma and `sourceSpinPlaneGenerator i 8` must agree entrywise with the perm/sign tables of the computation, including the factor 1/2 Lean uses elsewhere. B1 (L) already decides an equality of this kind through its private `gammaInt` table, so this is largely in hand.
2. **Label order.** `pairedLabelEquiv` must match the computation's colour-major index x = 16c + b, and the native mode convention (mode k = 3⌊b/2⌋ + a, Majorana parity b mod 2) must match the packed seed. The packed-seed and byte-parity gates already bind the seed bytes in this convention.
3. **Generators in adapted modes.** The commutators of each Lean generator with the 24 adapted modes (and their adjoints) must equal the computed coefficients: 11 generators plus 5 torus operators. This extends B1's `thetaMode_commutator` method (L) from two diagonal and transverse cases to these. The torus operators can be *defined* in Lean as commutators [K_{i8}, K_{j8}], which are proportional to K_{ij}: in Clifford terms [Γ_iΓ_8, Γ_jΓ_8] = −2Γ_iΓ_j when Γ² = 1, and the Fock map is a Lie homomorphism up to the scale κ verified in the audit (A, C). Their annihilation of any Lean-annihilated vector is then immediate: [A,B]v = A(Bv) − B(Av).
4. **Adapted Fock basis.** An explicit adapted vacuum in `Fermion 2` and the 2²⁴ adapted basis vectors, or at least the 14,288 zero-weight ones. The computation gives the native↔adapted intertwiner as 12 local two-mode blocks.
5. **Elimination certificate in Lean.**
   - The 14,287 union-find steps must be replayed over the exact ring ℚ(i,√2), or over F_p together with a formal rank-lifting lemma (ring homomorphism ℤ[i,√2,½] → F_p and determinant compatibility; A).
   - Rough cost: 33k nonzeros at the measured 0.2–0.5 ms per operation, plus growth of the field elements. That is minutes to hours of kernel time; no pilot has been run.
6. **Gauge.** Lean's colour Fock generators must be identified with `col_gen`. The declaration that gives the seed's colour annihilation needs to be located: the AM gauge-scalar gates are the lead, but this was not confirmed in this session.

**Alternative.** Uniqueness is needed only to transfer singlet-model computations to the Lean seed. A direct coordinate binding of the Lean seed (19,136 integer entries) to the model seed, through the intertwiner, would bypass items 3–5. It is not obviously cheaper, because the model seed lives in the adapted basis. Both routes remain open.

## 6. F: relational distinctions

The results above separate five properties:

- **Relational determination.** Every margin quantity is fixed by the seed, the operators and the coefficients. C shows the margin is determined only through the *coefficients' extremal alignment*, not by identities.
- **Representational compression.**
  - The statement compresses: A-only (BX), and an extremal eigenvalue on a 16-dimensional span.
  - The fixture design compresses partly: about 37% fewer expensive fixtures.
  - Uniqueness compresses to Lean's 8 + 3 generators.
- **Numerical precision.** About 23 bits per datum are enough. Precision is not the limiting factor.
- **Computational evaluation.** The number of contractions dominates. Lane packing reduces the kernel's per-vector cost by tens× when many vectors share an operator, which the workload barely provides.
- **Certification cost.** This adds the front-end input cost (1–2 ms per element), now measured. It is comparable to or larger than the kernel's per-operation cost.

The enclosure finding generalizes within the tested scope: weakening precision, the endpoint or the fixture class does not by itself buy computational accessibility.

## Next decisions for the owner

1. Review and dispatch BX: the workflow `bfss-fixed52-bx-aux-endpoint-strict.yml` on `main`. It is independent of O5.
2. Optionally authorize a bounded pilot of obligation 5, the union-find certificate in Lean, on one weight block. This is the first piece of a native seed characterization.
3. Native O5 remains unauthorized. No current lever reaches 100×, and the hybrid design saves about a third of the expensive fixtures.
