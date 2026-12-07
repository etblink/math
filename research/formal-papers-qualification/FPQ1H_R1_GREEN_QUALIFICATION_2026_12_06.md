# FPQ-1H R1 — GREEN_QUALIFIED

[Run 47761540278](https://github.com/etblink/math/actions/runs/47761540278), job 146436909503; launch dfcbff8ed84fdeeee4b47058d39c77b474022bf5; exact candidate fb690df2ca8636e53d068c4ac690b17a7ff3c13d. [Artifact 16035130380](https://github.com/etblink/math/actions/runs/47761540278/artifacts/16035130380) downloaded and independently SHA256 verified: 563552856e1afc281a608c9a76dc9f36893f66e1aa25c94488989a7114855620. Receipt NATIVE_STRICT_REPLAY_PASS; sentinel FPQ_1H_R1_NATIVE_SOURCE_INDEPENDENT_STRICT_GREEN. Nine runner stages all exit 0. Native 4533ms, consumer 2879ms, adapter 6830ms, adapter consumer 3992ms, norm core 5632ms, norm consumer 7049ms. 8908 Mathlib cache files, nine closure pins, strict clean checks. Lean 4.34.1 commit 5045d0056413266e57c625dcd7c365b10e377c52. Exact computational controls 18 positive/3 negative; validator 3 positive/12 negative. All 19 roots independently inspected in receipt and logs, all exactly [propext, Classical.choice, Quot.sound].

New roots:
- FPQRectangularNorm.isometry_norm_le_one
- FPQRectangularNorm.complement_norm_le_one
- FPQRectangularNorm.coercive_vector_lower
- FPQRectangularNorm.coercive_right_factor_bound
- FPQRectangularNormConsumer.tangential_component_bound
- FPQRectangularNormConsumer.perpendicular_component_bound
- FPQRectangularNormConsumer.rectangular_polar_error_bound

Core source 3234d2774b16d94513f2d16bf7057f2b0488ff5c; consumer f95cd28b4f244fcef7ef26c34beec7f84f6c4863; runner 8ac181e8d30b4a85d96f3c23ce5eac7ecdc633e1. Norm olean SHA256 6d6f2306712f59f5cb42dca7168a739797720595c582bfbaeae978ec6e707e6a. Donor core and adapter hashes match previous GREEN. See [FPQ-1G R2](FPQ1G_R2_GREEN_QUALIFICATION_2026_12_06.md) and [FPQ-1F R4](FPQ1F_R4_GREEN_QUALIFICATION_2026_12_06.md).

Qualified estimate for supplied isometries J,Q and self-adjoint factors A,B, unit quadratic lower bounds a,b, a+b>0, b>0 and error <= delta>=0: ||Q-J|| <= sqrt((2 delta/(a+b))^2+(delta/b)^2). No equal-image hypothesis and no inverse construction in the perpendicular estimate. This does not establish existence of Q,B, the lower quadratic bound of B from the error alone, or any physical spectral or bundle conclusion. Next FPQ-1I: first derive the perturbed vector lower bound m-delta and then specialize the component bounds to the exact m/7 threshold, retaining the supplied quadratic lower bound on B until positive-factor spectral bridge qualifies. Main untouched.
