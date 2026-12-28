Please read critically a set of formal statements in the public repository etblink/math, at commit 491137a1c444699abb4c46a3188efe59e755c512. You are the first outside reader of these statements. Two of them (questions 4 and 5) follow arguments of another assistant, who therefore cannot be the independent reader. Look for what is wrong, too broad or unstated. Agreement is not the aim.

Main files:
https://github.com/etblink/math/blob/491137a1c444699abb4c46a3188efe59e755c512/research/multiplets-20261227/lean/ExtendedPart.lean
https://github.com/etblink/math/blob/491137a1c444699abb4c46a3188efe59e755c512/research/multiplets-20261227/lean/AngularGrowth.lean
https://github.com/etblink/math/blob/491137a1c444699abb4c46a3188efe59e755c512/research/multiplets-20261227/lean/SpinSplit.lean
Prose version, with the claims M1 to M5:
https://github.com/etblink/math/blob/491137a1c444699abb4c46a3188efe59e755c512/research/multiplets-20261227/RESULT_2026_12_27.md

Definitions they use:
Setting, Stable, Reduces, DiscretePart, discretePart: https://github.com/etblink/math/blob/491137a1c444699abb4c46a3188efe59e755c512/research/claim-a-20261223/lean/ChargeClosure.lean
heavyCore, heavy_setting (the earlier theorem, qualified as CLA7): https://github.com/etblink/math/blob/491137a1c444699abb4c46a3188efe59e755c512/research/claim-a-20261223/lean/DiscretePart.lean
oddPhysical, space_bound: https://github.com/etblink/math/blob/491137a1c444699abb4c46a3188efe59e755c512/research/rotation-sectors-20261226/lean/OddSpace.lean
K n, the rotation sector (n,0,0,0): https://github.com/etblink/math/blob/491137a1c444699abb4c46a3188efe59e755c512/research/rotation-sectors-20261226/lean/Sector.lean
kin_le: https://github.com/etblink/math/blob/491137a1c444699abb4c46a3188efe59e755c512/research/claim-a-20261223/lean/LowEnergy.lean

Setting: H is the relative SU(2) BFSS matrix-model Hamiltonian on gauge-invariant L2 states, with sixteen closed supercharges Q_a, Q_a^2 = H. "Heavy" functions have rotation types with lambda_2 + lambda_3 >= 3. K+ is the smallest closed subspace that contains the heavy core functions and the core functions of odd type (n,0,0,0), and is stable under the charges.

Questions:
1. M1 and M3 against the structure DiscretePart, field by field. Do the fields say "on K+ the spectrum is discrete and positive" and "on the complement of K+ the spectrum of H is still [0, infinity)"? The structure speaks of eigenvectors and approximate eigenvectors, not of a spectrum. Is the step from the fields to these words complete, and is anything needed that is not stated there?
2. setting_sup joins two families of eigenvectors. Are all fields of Setting proved for the joined family, including finite dimension, finitely many eigenvalues below a bound, and the lower bound min(e, e')?
3. contains_heavy, contains_sector, zero_mode: do they say M2 and the second half of M3? Does contains_sector hold for every odd n and for the whole sector, not only for core functions?
4. odd_uniform (M4): is the bound chosen before n, so that one bound serves all odd sectors? Is finite_family applied correctly?
5. growth (M5): are a, C and s chosen before n? Check radius, centrifugal, coercive and level_bound: the constant 27/4, the sign and size of the internal (spin and fermion) part, the case where w - s is negative, the point x = 0, and the step from highest-weight functions to the whole sector.
6. Section "What it means for multiplets (A)" of the prose is not in Lean. Check the argument: (a) S x (l,0,0,0), with S = 44 + 84 + 128, contains types (k,0,0,0) only with k = l mod 2, and always contains (l+2,0,0,0), for all l and not only for the computed l <= 8; (b) hence K+ is the sum of all positive-energy multiplets except R = (l,0,0,0) with l even; (c) the spectrum [0, infinity) for R = (2,0,0,0). Which facts are used without proof?
7. Do you know a published result that contains or contradicts any of this? Please cite only what you have opened.

For each question answer: correct, wrong, or cannot judge, with the declaration or line that decides it. Name anything that stands only in a comment. Say which files you actually opened, and whether you ran Lean. If you did not run it, do not say that the proofs are verified.
