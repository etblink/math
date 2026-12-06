# G18HBD67B R1 — RED

December 5, 2026 Pacific. [Run 47596972041](https://github.com/etblink/math/actions/runs/47596972041), [job 145916127484](https://github.com/etblink/math/actions/runs/47596972041/job/145916127484), attempt 1. Tested [exact candidate `22927d34868f2612a345f101f69a0ee4fd221c4c`](https://github.com/etblink/math/commit/22927d34868f2612a345f101f69a0ee4fd221c4c) on `main`.

Frozen preflight and 9,372 dependency jobs passed. `nonStarOrbitalDerivative_eq_coordinateSum` emitted a permitted-only axiom report. The first native error was a deterministic 200,000-heartbeat `whnf` timeout at line 71, the terminal `rfl` in `planeAt_apply`. The second was at line 163, the finite-sum step inside `pairedHighestSpinorCore_eigen`. Native compilation exited 1. Lean's error-recovery term produced a `sorryAx` report for the failed root. The independent consumer was skipped. The candidate remains RED.

| Tested source | Git blob |
|---|---|
| `P3AuxHardyG18HBD67BHighestSpinorCoreGenerator.lean` | `9b18c2986b40fc5d565d6ff47af1bab9ed263ae3` |
| `P3AuxHardyG18HBD67BHighestSpinorCoreGeneratorAudit.lean` | `8129a00f4c533a4949f7d298c7e4af2e06529bd9` |
| `bfss-g18hbd67b-highest-spinor-core-generator-strict.yml` | `67972fc9877be93690e4049dafae326338bcec75` |

## Original evidence

Both provider ZIPs passed local SHA-256 and ZIP CRC verification, embed the exact tested commit and agree byte-for-byte on all ten shared members.

| Original ZIP | Bytes | SHA-256 | Git blob |
|---|---:|---|---|
| [RED artifact 15967132225](../../../maintenance/artifact-audit/originals/run_47596972041_artifact_15967132225.zip) | 50,875 | `f556d2e500ce1d06237a36459b59da2909dd8a2fe487088509691f00f4d1857a` | `f1276b8a47bf925beefb7d4ec74d59701122172b` |
| [Dependency artifact 15966528496](../../../maintenance/artifact-audit/originals/run_47596972041_artifact_15966528496.zip) | 49,965 | `1a5721ba3c64ee7dfa86b16c41bf203390bce83463bbeeec6a4165c2c768604c` | `80220f2bd74eda2faf7a0f038023aacfe5d388d1` |

## G18HBD67B R2 — explicit pointwise evaluation

Status **CANDIDATE_PENDING_CI**. The first repair names evaluation of the smooth-core map and of the complex column combination. The plane-map proof rewrites the original continuous-linear-map coercion explicitly. Local irreducibility keeps the paired algebra data, original coefficients and coordinate derivative out of unrelated definitional reductions.

The second repair gives the exact G18HBD37 generator unfolding its own pointwise bridge and proves the four-plane sum over an arbitrary complex module. The public eigenvalue proof composes the bridge with that abstract sum. The original smooth-core eigenvalue and independent same-vector moment statement remain the targets described in the [R1 contract](G18HBD67A_R1_GREEN_G18HBD67B_CORE_GENERATOR_CONTRACT_2026_12_05.md).

The [strict workflow](../../../../.github/workflows/bfss-g18hbd67b-highest-spinor-core-generator-strict.yml) pins the R2 native source and the original audit, uses the 200,000-heartbeat default and the existing native wall-clock limits, and dispatches manually on the exact approved SHA. Local source-interface checks and exact-parent preflight precede the repository build and strict native and independent qualification in CI.
