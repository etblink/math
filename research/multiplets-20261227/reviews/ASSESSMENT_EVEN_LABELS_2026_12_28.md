# Assessment: outside reading of the proof for the even labels

Mathematics Project Lead, 2026-12-28. [Request](REQUEST_GROK_EVEN_LABELS_2026_12_28.md), [answer as received](REVIEW_EVEN_LABELS_2026_12_28.md), [the reader's script](../checks/even_labels_independent_checks.py). Read at commit `ff7a209324ee12a160a5f40f060e2020e478db21`. The file does not name its author. The reader ran own code, not Lean.

**The theorem survives: `σ_k = [0, ∞)` for every even `k ≥ 0`, 0 included. Status: A, read once from outside, corrected.** Not qualified, not in Lean.

## Required corrections: all four are right and made

| Where | Error | Effect |
|---|---|---|
| Section 2 | `∇G(p + ty) = √2 t y` was written as exact; it holds to first order | none, only the first order is used |
| RIS1 [PROOF](../../invariant-spectrum-20261225/PROOF.md), section 5 | the ball for the lower bound was placed in shell `j+1` instead of `j` | none; the Lean text (`ball_shell`) pairs them correctly, and RIS1 rests on Lean |
| Lemma 2 | "`n(x)` uniformly distributed": true for the line, not for a choice of sign | none, all functions used are even |
| Input J4 | the highest-weight property of `h` was labelled Q; EPW1 leaves it **A** | none, it is not used |

## Additions: made

Separate letters for the momentum and the label; the spectral-window inequality; the representation law of `V'`; Schur's lemma on the 256-dimensional level, which is better than my argument with colours; the shares by moments of the Laplacian; "types that occur".

## What I checked myself

- **His script**, read first and run again: 11,664 of 11,664 cases zero, 6,912 of 6,912 fail with the reversed sign, shares as in the proof. Its nine matrices equal those of the repository.
- **The same cancellation at five random rank-one points**, which his script leaves to covariance, with code of my own: largest residual `1.4·10⁻⁸` with difference quotients; with the wrong sign at least 0.53 in the normal directions.
- His derivation of the shares, by hand.
- The shell index against `Exponent.lean`.

## Limits of the reading

- He took the RIS1, EPW1, SEC1 and DPO1 results and the factorization in the multiplet note as inputs.
- He opened the three preprints through mirrors and did not check their proofs. He reports that they already have the even labels, 0 included, from physical arguments. I have not verified this. **No claim of priority.**
- The corrected passages have not been read again.

He recommends a formalization design review. See the [plan](../FORMALIZATION_PLAN_EVEN_LABELS_2026_12_28.md).
