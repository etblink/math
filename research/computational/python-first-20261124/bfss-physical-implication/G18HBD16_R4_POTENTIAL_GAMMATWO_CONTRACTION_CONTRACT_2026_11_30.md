# G18HBD16 R4 potential gammaTwo audit contract

November 30, 2026 Pacific. Baseline `e353e70774d74c3ca1869e1acc00a948e2cf9561`. **STAGED_UNTESTED.** The [R3 diagnosis](G18HBD16_R3_RED_DIAGNOSIS_2026_11_30.md) documents the successful native build and the stale path in the independent audit command.

R4 puts the independent audit path in one workflow setting. Preflight checks that file, the blob manifest records it, and the native step uses the same path when invoking Lean from the `lean` directory. Source blob `e23c92f044d9d263fa048ec1173ff19522be7a70` and independent consumer blob `520b7e809380153ad1727820e8440ac07af4abe8` match R3.

The [strict workflow](../../../../.github/workflows/bfss-g18hbd16-potential-gammatwo-contraction-strict.yml) requires the exact main SHA, 126 frozen pins, all three manifest entries, the native build, the paired audit and both allowed axiom reports.
