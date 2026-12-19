# FIXED52 native scalar margin — scope and decision record

December 19, 2026 Pacific, 12:30. Project Lead record. Evidence type: **analysis of existing records**. No new computation or proof is claimed, and no status changes.

After [BU](FIXED52_BU_R2_GREEN_COMBINED_ENDPOINT_HANDOFF_2026_12_19.md), the only open native premise for existence is BT's strict inequality `66(literalA + literalH/16) < 25·literalMass`. This record carries out the check the [trace derivation](FIXED52_TRACE_ASSEMBLY_DERIVATION_2026_12_19.md) required before choosing higher-degree Lean targets: what the literal contractions actually need, read from the archive.

## What the integrands are

Natively, `originalGaussianTrial` is a sum over the 52 rows of three factors: the row coefficient, an orientation-averaged Gaussian profile `gaussianProfile (widths r)`, and `Sᵅ Uᵝ · originalTrialCore f p (X)`. The last is a Fock-valued polynomial core ([`BFSSFixed52LiteralFirstJet.trial`](../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSFixed52LiteralFirstJet.lean), [`BFSSFixed52GaussianProfile`](../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSFixed52GaussianProfile.lean)). So M, H and A expand into ordered pairs of homogeneous sections: 16 × 16 = 256 pairs over 12 width blocks. In each pair, the profile product multiplies a pointwise inner product of cores, and those inner products are the seven contraction families (mass, y, v, τ, β, ν, t). This is the structure the [determinant-MGF audit](local-exact/FINAL_ANALYTICAL_AUDIT.md) evaluates.

## The degree check

The [source-rank receipt](fixed52_literal_source_rank_receipt_2026_12_18.json) lists polynomial degrees in X and basis sizes (columns) per family:

| Family | Degrees | Largest basis |
|---|---|---:|
| mass | 2–16 | 10 |
| y | 4–16 | 10 |
| v | 6–18 | 12 |
| τ | 0–14 | 8 |
| β | 2–16 | 10 |
| ν (matrix) | 2–16 | 25 |
| t (matrix) | 4–18 | 30 |

That is 54 family-and-degree cases and 1,312 global polynomial identities in all.

The MGF computation needed Gram-moment degree up to **11**: it uses `cap=11` and 2,254 MGF coefficients. Its archived [degree-10 attempt](local-exact/audit_mgf_degree10_red.log) failed closed on the degree assertion. That is negative evidence that degree 10 isn't enough.

The local Lean chain from December 19 (now replayed, see the [trace assembly](FIXED52_TRACE_ASSEMBLY_LOCAL_REPLAY_2026_12_19.md)) covers Gram degree **1**: the first Gram moment, the trace, the volume and the orientation factor. Degrees 2 to 11 are not covered.

## What a native proof of the margin needs

1. **W1, polynomial identification.** Native theorems that each pointwise core inner product equals its family polynomial in the Gram invariants, for all 1,312 identities. Today they rest on the archive's exact finite rank argument plus C++ occupation arithmetic. Two routes are possible:
   - **(a) Direct expansion.** Generated, sharded certificates in the style of AF–AJ.
   - **(b) Invariance plus finite evaluation.** This needs a native invariant-polynomial argument for the Gram reduction, which doesn't exist in the repository.
2. **W2, Gaussian and orientation moments.** Native evaluation of `∫ P(G) · profileₐ · profile_c` for Gram polynomials up to degree 11, at each of the 12 width blocks, with exact rational output times the common scale. This needs:
   - a general moment lemma (a Gaussian integration-by-parts or Wick recursion, or the determinant MGF);
   - higher orientation integrals that extend `rationalOrientation`;
   - generated evaluation of the 2,254 coefficients.
3. **W3, assembly and arithmetic.** Sum the 256 section pairs with the frozen coefficients, then prove the rational inequality. `BFSSFixed52ScalarMargin` already does the final arithmetic, and BU consumes the result.

A certified enclosure doesn't avoid W1 or W2. It only relaxes W3's precision, within the [error budget](FIXED52_ENDPOINT_ERROR_BUDGET_2026_12_19.md).

**Size.** Each workstream is comparable to the AF–AL program, which needed several gates, generated modules and sharded CI. None of them is one gate.

## Options

- **A. Full native program: W2, then W1, then W3.** The end state is unconditional native existence. This is the longest path.
- **B. Native conditional margin first.** Prove W2 and W3 natively, with the seven family identities stated as explicit Lean hypotheses. The result: if these finitely checkable polynomial identities hold, the margin holds. This removes the MGF integration and the arithmetic from the trust base and isolates W1. W1 could follow later.
- **C. Stop the native program at BU.** Treat the margin as an audited computer-assisted argument, and spend the effort on independent review of the finite-to-analytic join and the archive.

The owner decides the path, since each option commits weeks of gate work. Whatever is chosen, the first concrete step for A or B is the same: a general Gaussian moment lemma beyond degree 1. That can be developed locally in Lean now.

## Owner decision (December 19, 12:35 Pacific)

The owner chose **option B**. Prove the Gaussian and orientation moments (W2) and the assembly and arithmetic (W3) natively, with the seven family identities (W1) stated as explicit Lean hypotheses. W1 stays the audited finite computation until it's taken up separately. The first step is a general Gaussian moment lemma beyond Gram degree 1, developed locally with `local_lean_strict.sh` and committed one step at a time.
