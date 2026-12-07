# FPQ-1M R1 — GREEN_QUALIFIED

[Run 47767341082](https://github.com/etblink/math/actions/runs/47767341082), job 146455462301, launch bdc8bf1975c26870cb58b74965d04c1b5c403a9f, immutable candidate f556d381cbde332568dd47d5cdf4d2da3e7e11fb. [Artifact 16037252108](https://github.com/etblink/math/actions/runs/47767341082/artifacts/16037252108) downloaded and independently rehashed: SHA256 f22c1beb1586e419856a45967abe9e706f22268f90c469f7b52f12c89920bd0e, matches provider. Receipt NATIVE_STRICT_REPLAY_PASS; sentinel FPQ_1M_R1_NATIVE_SOURCE_INDEPENDENT_STRICT_GREEN; 19 stages exit 0. Nine exact dependency pins; 8908 Mathlib cache files. All 35 roots exactly [propext, Classical.choice, Quot.sound]. Uniqueness olean SHA256 8a46143e628718e8552550137b9fe38a8fdbac164314c1c4b947289ab1eff7bb; previous donor core hashes match. Validator fixtures 3 positive/12 negative and two exact computational replays completed.

New roots:
- FPQPolarUniqueness.square_root_unique
- FPQPolarUniqueness.polar_isometry_unique
- FPQPolarUniquenessConsumer.polar_factors_unique

Core blob 77059f56ec1cf34a645e564d6362f9113c3baf9e, consumer 17f7583150f87b2af52c83ed40527fa620c8ee9a, runner 43bd7e16fc16404d95c1773d0e5869a0b934c2c7. Coercive positive square root uniqueness follows from the Sylvester kernel, and frame uniqueness from right cancellation. Together with [FPQ-1L](FPQ1L_R1_GREEN_QUALIFICATION_2026_12_06.md), this closes existence and uniqueness for supplied original factor and perturbation within delta<=m/7. Does not claim rank-deficient uniqueness. Next FPQ-1N: abstract spectral gap along straight interpolation of original isometric involution and perturbed operator, with explicit norm conversion premise; then original Gamma9 carrier norm conversion, spectral projection and bundle continuity separately. Main unchanged.
