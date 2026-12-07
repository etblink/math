# FPQ-1G R2 — GREEN_QUALIFIED

[Run 47760622033](https://github.com/etblink/math/actions/runs/47760622033), job 146433962019; launch 6470b972af9e86645e60249963131782bb2a1aee; exact candidate 2409bde2df21815eac326ffa920b85b40c037af8. Artifact [16033922057](https://github.com/etblink/math/actions/runs/47760622033/artifacts/16033922057) downloaded, independently SHA256 verified dc33fb426738445a46baef206ce9084d039bafa63f7fc75b1daf784e069af0bb. Receipt NATIVE_STRICT_REPLAY_PASS; sentinel FPQ_1G_R2_NATIVE_SOURCE_INDEPENDENT_STRICT_GREEN. Seven stages all exit 0. Native 3578ms, consumer 2480ms, adapter 4530ms, adapter consumer 2993ms. 8908 Mathlib cache files restored, nine exact dependency pins, tracked clean before and after. Validator 3 positive/12 negative; exact computational 18 positive/3 negative. FPQ-1F R4 six roots replayed unchanged; core olean SHA256 71097d33f1cb3dfa56c5103d47589362221710493452091809126c6c4a4ec774. Adapter olean SHA256 ed43b03b0d2a872ec7c50926bb919be0c019cfaa0a252f9a0bd939add59618ac unchanged by independent consumer.

New theorem roots, each exactly [propext, Classical.choice, Quot.sound]:
- FPQRectangular.sylvester_residual
- FPQRectangular.perpendicular_residual
- FPQRectangular.components_orthogonal
- FPQRectangular.components_sum
- FPQRectangularConsumer.tangential_residual_bound
- FPQRectangularConsumer.rectangular_component_bound

Adapter blob 92e1f2f9b9ac9d5ae503089123708e286844bccb, consumer 377426e00943616346a8040d2fe1596a36915c0e, runner 6a5dd740d440bf3c91198a96b0dcfa42f002ba34. See [R1 RED](FPQ1G_R1_RED_R2_API_REPAIR_2026_12_06.md) and [FPQ-1F R4](FPQ1F_R4_GREEN_QUALIFICATION_2026_12_06.md). This establishes residual/decomposition structure and its consumption, not yet the error-only quantitative estimate, polar existence or physical transfer. Next FPQ-1H: derive both norm bounds from actual isometries, positive quadratic lower bounds and norm of the error; use qualified orthogonal component bound. No assumptions of equal image or commuting factors. Main unchanged.
