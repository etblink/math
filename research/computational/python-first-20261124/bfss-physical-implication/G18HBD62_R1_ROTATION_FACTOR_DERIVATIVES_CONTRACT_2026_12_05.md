# G18HBD62 R1 — actual rotation factor derivatives (candidate pending CI)

December 5, 2026 Pacific. Parent 9752e347534834367c304ba7f010dceed0a6a2af. Prior qualification [G18HBD61 R1](G18HBD61_R1_GREEN_QUALIFIED_2026_12_05.md), run 47504557467, remains unchanged.

## Scope

Isolate the derivative at zero of the actual real spatial and spin matrix exponentials, the orbital row-action coordinates, and the bounded Fock unitary on the original carrier. Use the pinned Mathlib theorem `hasDerivAt_exp_smul_const` (Analysis/SpecialFunctions/Exponential.lean at d13f23b723b8a846827a245b89c10fc7d3f11612), not a new exponential construction. For the Fock operator, use the symbolic completeness construction from qualified G18G and restriction of complex scalars to real angles. The orbital coordinate linear functional is evaluated in the row convention of G18HBD8.

The independent consumer checks both literal (0,8) orbital signs (-X_8, +X_0), the 1/2 gamma bivector spin coefficient, and the G18HBD24 source color quadratic normalization. This is a deliberately smaller subgate of the G18HBD62 proposal. The moving smooth-column chain/product rule, non-star-plane transport, finite spin highest-weight vector, and four-plane eigenvalue remain open. No physical conclusion changes.

## Frozen candidate

| Input | Blob |
|---|---|
| Native | 26f63fd466d31918ba914337f017d25a845be28a |
| Independent consumer | 939441ab2204529af3f04ac67a65e5e88c079195 |
| Workflow | 52a4f0e78e03a52d1dc6af473613652805b60e65 |

Exact parent and candidate SHA, native/audit blob and import checks, five dependency pins, pinned Lean and Mathlib, fresh native olean with SHA-256, synchronous 150-second native and independent limits; four native roots and four independent roots must all report only permitted axioms. Evidence preserved on failure. No local Lean check; candidate unqualified until strict CI. Manual dispatch on main only. If RED, inspect first causal failure rather than widening the timeout.

Next after GREEN: lift coordinate derivatives to the native Boson curve, evaluate the bounded Fock derivative on a moving smooth column, differentiate the spin-column coefficients, and combine via G18HBD61. Then handle non-star planes and highest-weight eigenvector separately.
