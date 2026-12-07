# FPQ-1F R4 — GREEN_QUALIFIED

2026-12-06 Pacific. [Run 47759311437](https://github.com/etblink/math/actions/runs/47759311437), job 146429801713, launch 36688ddd4ef4e995e77ad56e8e9cd8a505186f44; exact tested candidate d777af66c40ca07d9eb1dc0076980938ae9f4231. [Artifact 16034005059](https://github.com/etblink/math/actions/runs/47759311437/artifacts/16034005059), ZIP independently SHA256 verified bf5ee0c6375170192b3224b9935e66819b455d9981116aea9426ab988bc7e9fa. Receipt status NATIVE_STRICT_REPLAY_PASS and workflow sentinel FPQ_1F_R4_NATIVE_SOURCE_INDEPENDENT_STRICT_GREEN. Native exit 0 (4696 ms); consumer exit 0 (3169 ms); same core olean SHA256 71097d33f1cb3dfa56c5103d47589362221710493452091809126c6c4a4ec774 as R3. Strict warnings-as-errors and autoImplicit false; Elab.async false. Exact Lean 4.34.1 commit 5045d0056413266e57c625dcd7c365b10e377c52; Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 plus eight closure dependencies match canonical manifest. 8908 cache files restored; tracked cleanliness and pins checked before and after. Validator fixtures 3 positive / 12 negative; exact rectangular replay 10 positive / 1 negative; Sylvester replay 8 positive / 2 negative. No skipped stage.

## Exact theorem atlas roots and transitive axiom receipts

All six below print exactly [propext, Classical.choice, Quot.sound]. No forbidden axioms, no missing reports.
- FPQPolarCore.sylvester_pair_bound
- FPQPolarCore.sylvester_lower_bound
- FPQPolarCore.orthogonal_sum_bound
- FPQPolarCore.polar_gap_constant
- FPQPolarConsumer.sylvester_kernel_trivial
- FPQPolarConsumer.strict_quarter_of_components

Core source [FPQPolarCore.lean](native-draft/FPQPolarCore.lean), blob b3d76aa85c65535d19a7297bd38b923252514126; independent consumer [FPQPolarConsumer.lean](native-draft/FPQPolarConsumer.lean), blob ccc07bfac72a2eeb307c9c6fec762fbed86bf7d3; runner qualify_fpq1f_r4.mjs blob 73408bfee622a7d524efba4d78bd111e4d77191b. Path native-draft is historical; these exact bytes now qualified on this research branch, not integrated in canonical Lean tree. The finite-dimensional coercivity estimate (a+b)||X|| <= ||AX+XB|| constructs the maximizing pair and requires neither self-adjointness nor commuting factors. The orthogonal-sum bound requires neither finite-dimensionality nor completeness. The consumer proves kernel triviality for a+b>0 and strict quarter bound for component bounds 1/6 and 2/13.

## Boundary and next dependency

R1 environmental RED, R2 native linter RED and R3 consumer linter RED remain preserved. No donor PaperLib import or external megatheorem; this result is native pinned Mathlib research. Does not qualify full rectangular perturbation adapter, spectral projection, eigenbundle topology, physical ART transfer, or external formal-papers axiom closure. Next FPQ-1G: derive the rectangular identities and norm estimates from actual isometric factorizations, first algebraic residual identities, then estimates, square root existence/positivity separately. Main unchanged. Branch qualification uses narrow branch/path push triggers; main manually dispatched by owner.
