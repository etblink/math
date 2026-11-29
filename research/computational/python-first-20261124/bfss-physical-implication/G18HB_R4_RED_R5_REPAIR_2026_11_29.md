# G18HB R4 RED and R5 candidate

[Run #46322537961](https://github.com/etblink/math/actions/runs/46322537961) tested main commit `89872eb13d8d069de909dbab08e7f723f6e497d7`. The 65-pin preflight and the Lean 4.34.1 and Mathlib restore passed. Both symbolic Euclidean declarations reported only `propext`, `Classical.choice`, and `Quot.sound`. The first causal failure was a deterministic kernel timeout checking `scaled_plane_commutator` at line 56. The missing declaration then caused the unknown-constant error in `planeMajorana_intertwine` at line 82. The independent paired consumer did not run.

R3 timed out during elaboration. R4's local irreducibility reached kernel checking, where the diagnostics still show reductions of `PiLp`, `Fermion`, and continuous linear map coercions. The diagnostics identify the failing declaration and observed reductions. They do not isolate a single kernel conversion as the cause.

## Evidence

- Tested source `7a388bf76c81070736fa5d3827dab77edb594e6b`, paired consumer `1e1847c87c23b3b6a9bfdaeb44371a12b608b935`, and workflow `e3b467e96a2b663df1fcfc6644b61ded02a77574` match the archived tested blobs.
- [Original job transcript](G18HB_R4_original_job_141533773294.log), Git blob `73620000feea249fafba486e09775eae195b6b44`.
- [Provider archive](https://github.com/etblink/math/actions/runs/46322537961/artifacts/15334208943), 15,617 bytes. Downloaded SHA-256 `b745e2087774519846c6a51050bcfe2e9676c2342463e5ddd94e00ba94d867ba` matches the provider digest. All eight ZIP entries passed CRC checks, with the tested commit and file identities confirmed.

## R5 candidate

Move the real-to-complex scalar conversion, sum congruence, and coefficient-matrix reduction to one private theorem at symbolic Euclidean dimension. Compare real and complex scalars coordinatewise using the pinned Mathlib `Complex.coe_smul`, then invoke the existing `euclidean_scale`. The original-carrier declaration now applies this theorem directly to the qualified G18G `planeK_commutator`. This preserves the literal `planeCoefficients`, the original Majoranas and unitary, the public theorem statements, the paired consumer, and the R4 proof limits. G18HA and G18G remain pinned. The finite intertwining and unitary cancellation proofs are unchanged.

Candidate source blob `c88a630e3c8aec0c152da2d711c6bf54ca325863`. The preflight pins the new source and both R4 evidence files. The gate retains manual dispatch on exact main SHA, the strict source and consumer builds, and all six axiom reports. R5 is STAGED_UNTESTED pending native CI. Finite original Majorana covariance and subsequent physical charge/domain covariance remain unqualified.
