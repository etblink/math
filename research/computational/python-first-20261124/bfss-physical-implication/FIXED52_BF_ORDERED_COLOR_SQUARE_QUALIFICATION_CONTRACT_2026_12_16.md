# FIXED52-BF — ordered color-square and low-family transport

CANDIDATE / NOT_QUALIFIED. Exact BE R3 donor and qualification receipt: [BE green handoff](FIXED52_BE_R3_GREEN_BF_COLOR_CONTRACT_2026_12_16.md). Implements the RI ordered-square contraction candidate with separate row and column orthogonality hypotheses, rather than forcing a matrix inverse instance into the finite operator calculation.

For R rows=output, columns=input, y_i=R x_i, mixedK_a = sum_b R_ba K_b:
- coreZ(mixedK,x)=coreZ(K,y).
- E(mixedK,x)=R^T E(K,y) R. Its antisymmetric part transforms by the same two-sided contraction.
- Sum over strict color pairs of ordered squares equals one-half the full double sum (diagonal zero and reversed entries negative). Contract the two color indices successively using row orthogonality of R. Column orthogonality recovers x from y. Operator products retain their order; only real scalar coefficients commute.
- Literal familyOperator .S and .Phi agree for mixed K at x versus K at y, given invariantS x=invariantS y.

Nine root reports in diagnostics.Fixed52ExchangeChunks.ColorSquareBinding: mixed_pair_sum, mixBoth_square_sum, antisym_mixBoth, strictSquare_half_full, antisym_strictSquare_invariant, colorEntry_mixBoth, colorSquare_mixedK, coreZ_mixedK, lowFamilies_mixedK. The literal private colorSquare and phiNumerator are accessed using the same Batteries OpenPrivate pattern as the qualified spatial donor. BF intentionally stops at the generic real-algebra interface, not the actual conjugation or original Fock-vector evaluation. Next consume BE's actual forward K, original coordinate and both orthogonality identities, and AM's scalar invariant. H3 and normalized sphere-measure profile transport remain distinct. No claim of physical-space membership or spectral existence.

Strict workflow .github/workflows/bfss-fixed52-bf-color-square-binding-strict.yml; local-exact template and qualification script. Restore 1222 exact BE closure modules; rebuild pinned dependency donors and the existing seed audit; fresh compile and kernel replay one new consumer, nine root axiom reports, expected closure 1223 modules. Same strict axiom gate and exact source/receipt/hash custody; no tracked Lean source changes. Source reviewed, not executed here. Dispatch exact main candidate.
