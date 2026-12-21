# O5: all seven identities discharged at A+C level; first existence milestone at A+C level (2026-12-21)

**Classification.**
- **A+C:** analysis plus exact computer-assisted evaluation.
- **Not native Lean qualification of O5.** The Lean hypotheses `hmass, hy, htau, hnu, ht, hb, hv` are still hypotheses inside Lean.
- **The CI-qualified (Q) part** is only the implication [BW](FIXED52_BW_INTEGRATED_GREEN_2026_12_21.md) `fixed52_conditional_nonzero_kernel`.
- **No physical validity** is implied.

## Result

At `originalFixed52Seed`, all seven O5 identities hold as mathematical statements with **N = 1** in exactly the Lean forms used by BW (`BFSSFixed52NativeLiteralMargin.lean`):
- `rowPair = N·massPoly`;
- `rowPairY Yn = N·famPoly yPair`;
- `tauR = N·rowsScal tauRows`;
- `sym nuMat = N·rowsMat nuRows`;
- `sym nuOf tR = 2N·rowsMat tRows`;
- `betaR = 2N·rowsScal betaRows`;
- `rowPairY CVn = √2·N·rowsScal vRows`.

**Existence (A+C).** Combine these with the Q theorem `fixed52_conditional_nonzero_kernel`. The original minimal physical normalized Hamiltonian `H₀` then has a nonzero normalizable zero-energy vector:

> ∃ k ∈ domain(H₀), H₀ k = 0 ∧ k ≠ 0.

This is the first existence milestone at the A+C level. Promoting it to Q requires native Lean proofs of the seven identities; that is the representation-theoretic route (b), next.

## Chain of the argument (per family)

1. **Polynomial class (A).** The Dec 18 [class argument](FIXED52_GLOBAL_POLYNOMIAL_UNIQUENESS_AND_SOURCE_BOUNDARY_2026_12_18.md) §§2–3 has three ingredients:
   - covariance from the qualified donors BK and AL/AJ;
   - orbit reduction to a nonnegative diagonal;
   - the fundamental theorem of symmetric polynomials.

   From these, each native contraction, restricted to D(x), is a scalar polynomial in (s, u, v) of weighted degree D/2. The tensor families ν and t take the form Σ_j p_j(s, u, v) Gʲ; odd D gives zero.
2. **Frozen side in the same class (C, exact).** Every frozen record of reconstruction `aef623ab` obeys a + 2b + 3c (+ j) = D/2, and odd-D records are empty (assembly scripts).
3. **Lean data is the frozen data (C, exact).** `BFSSFixed52TrialRows.lean`, which `massPoly`, `famPoly yPair` and the `rowsScal`/`rowsMat` row tables read, is record-for-record identical to the reconstruction JSON for all seven families (`trialrows_crosscheck.py`). The evaluation semantics Σ c·sⁱuˡvⁿGᵖ is analytical (A).
4. **Exact native values at the design fixtures (C, exact).**
   - Mass: [mass memo](FIXED52_O5_MASS_EXACT_DISCHARGE_2026_12_21.md).
   - y, v, t, τ, ν: all 13 Dec 18 fit fixtures, 256/256 section pairs exact in every check.
   - β: 10 of the 13 fit fixtures (001, 011, 012, 013, 023, 111, 112, 113, 122, 123), 256/256 exact (equal to 2× the frozen value). The design on this subset is re-verified to have full rank over ℚ.
5. **Full-rank designs (C, exact over ℚ).**
   - Scalar designs have dimensions up to 12 (v, D = 18).
   - Tensor designs (ν, t; 3 diagonal components per fixture, entries sᵃuᵇvᶜgᵢʲ) have dimensions up to 30 (t, D = 18). Every one has full column rank, and every dimension agrees with Dec 18.
   - Per-degree results are in `families_uniqueness_assembly_result.json`.
6. **Conclusion.** Each difference is in the class and vanishes on a full-rank design, so it is zero on every diagonal; covariance extends it to every X. ∎

## Exact evaluation method

**Checkers.** The native checkers `o5_y_native_check.py`, `o5_vt_native_check.py` and `o5_tau_native_check.py` run unchanged. Their operator transcriptions are those reviewed in earlier sessions (A).

**Fused β copy.** `o5_betaF_native_check.py` is a copy of `o5_beta_native_check.py` in which `B2` is rewritten as one exact bilinear kernel call. Each `Tn` is a single signed θ, because γ rows are signed permutations, so the sum is the same term by term. The copy is validated **bit-identical** both to the independent Python-integer native output and to the unpatched exact run at 001.

**Exact backend.** `ops` is replaced by an exact multi-prime backend: `ops_c.py` plus `o5fock.c`, with residues below 2³¹ and Gaussian-integer vectors.
- An integer bound β ≥ ‖v‖₂ is propagated rigorously: ‖θ‖ = 1 and ‖K‖ ≤ 16 by the triangle inequality, with exact integer coefficients.
- Every `inner` reconstructs by CRT only after asserting ∏p > 2 β(u) β(w) + 1.
- No floating point enters any certificate. Seven primes (217 bits) were used; the largest observed bound was 166 bits.

**Backend versions.** All four versions are kept in the tree, and each reproduces the mass certificates (001, 135) and the independent native outputs at 001 bit-for-bit.

| Version | Blob | Used for |
|---|---|---|
| v1 | `36ff3132` | y |
| v4 | `80e2b01a` | v/t, τ/ν |
| v5 | `9ae84b6a` | β; adds only `bilin` |

v2 and v3 were interim versions.

**Independent cross-validation at 001.** y, v/t, τ/ν and β are identical to the independent Python-integer native outputs. The mass Grams at 001, 135 and 234 are string-identical to those outputs.

**Negative controls.**
- Built-in controls: row sign; factor 2 (y); 1/330 (mass); class symmetry (τ, β).
- Single-prime CRT changes 42 to 43 of the 78 mass entries.
- Perturbed seed (one record +1): mass 128/256; y 128; τ 128 and ν 128; β 128; v 128 at 011; t 148 at 012. In each case only the identically-zero pairs remain equal.

  At 001 and 011 the t identity is insensitive, because t vanishes identically wherever two diagonal entries coincide (001, 011, 111), natively and frozen alike. This is recorded so that it is not mistaken for a failed control.

**Sources.** All source identities are asserted by blob:

| Input | Blob |
|---|---|
| Rows | `1fb46099` |
| Reconstruction | `aef623ab` |
| Seed | `91c57e1f` |
| `h3tensor` | `6f025a08` |
| `ops` | `4eb2715d` |

Checker and backend blobs are recorded per run: 4 checker/backend combinations.

## What remains (distinct milestones)

- **Native Lean qualification of the seven identities.** This is route (b): the Howe/Spin(6) model with baryon maps, the derivative and vector sectors, and binding of the seed.
- **Compiled analytical steps.** These cover the class argument, the orbit reduction, the operator transcriptions, and the row evaluation semantics.
- **Exact uniqueness of the seed from its invariances.** It is already established by exact character arithmetic (singlet count 1) together with exact annihilation of the frozen seed. A self-contained exact kernel certificate in the 16-dimensional model is planned.
