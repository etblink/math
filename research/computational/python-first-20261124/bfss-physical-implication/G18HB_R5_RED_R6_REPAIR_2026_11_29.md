# G18HB R5 RED and R6 candidate

[Run #46324364216](https://github.com/etblink/math/actions/runs/46324364216) tested main commit `756741b5f0df78f0e5092fc9ecbd392b50aa7f66`. All 67 source pins matched and the pinned Lean and Mathlib restore passed. The native build reported a deterministic kernel timeout at `scaled_plane_commutator` (line 79), followed by the missing declaration at `planeMajorana_intertwine` (line 90). Both public symbolic Euclidean roots reported only `propext`, `Classical.choice`, and `Quot.sound`. No independent consumer ran.

The symbolic scalar conversion helper emitted no error. Its use at the original Fock dimension still left kernel reductions through `Fermion`, `PiLp`, and continuous linear map coercions. R5 did not remove the first causal timeout. The diagnostics identify the remaining specialization boundary without establishing which definitional comparison exhausted the kernel budget.

## Evidence

- [Original job transcript](G18HB_R5_original_job_141539613898.log), blob `d1fb2a0504dba159a31135690b26fa118e4a4e8a`.
- [Verified provider ZIP](https://github.com/etblink/math/actions/runs/46324364216/artifacts/15335572038), 15,505 bytes, SHA-256 `c29b4f1200e2c1d88f18e66dbf96b195d5140126351ba6db2da939b9b7b267ff`. The provider digest matched the downloaded bytes and all eight ZIP entries passed CRC checks.
- Archived SHA and blob records match the tested main commit, source `c88a630e3c8aec0c152da2d711c6bf54ca325863`, independent consumer `1e1847c87c23b3b6a9bfdaeb44371a12b608b935`, and workflow `573139191ca9e06b55d606aee1617e4630f04932`.

## R6 candidate

Keep the operator family and coefficient matrix abstract during scaling, with the operator type fixed as the native `Fermion 2 →L[ℂ] Fermion 2` throughout. Reuse the qualified source real-to-complex scalar identity used by LB1C1 and the algebraic rewrite sequence from G18HA. The literal `scaled_plane_commutator` applies the resulting same-carrier lemma to G18G's `planeK_commutator`. This removes the symbolic-to-concrete operator conversion from the failing proof term. The source and independent consumer statements, remaining proofs, proof budgets, and strict acceptance contract are unchanged.

Candidate source blob `369f8d6daf472e0f9b3eb5db9c4bd2053c474971`. R6 is STAGED_UNTESTED. Its first test is whether the native helper and the original scaling declaration check at the fixed budget. Full qualification still requires native build, independent paired SU(2) consumer, and six allowed-only axiom reports.
