# FIXED52-J R1 RED; R2 scalar order repair

[Run 47948144855](https://github.com/etblink/math/actions/runs/47948144855), [job 147078910147](https://github.com/etblink/math/actions/runs/47948144855/job/147078910147), exact candidate f3d195cf597f0bfdfe87eea4a46368fcd20a75d2. Preflight, 9,058 dependency jobs and rebuilt seed and Yukawa donors passed. Native exit 1; independent consumer skipped. Single unsolved goal at BFSSFixed52H3Covariance.lean:119:45: (O l j * O k j) • (P k * B * Q l) = (O k j * O l j) • (P k * B * Q l). Both native roots report error-recovery sorryAx; not qualified. No timeout. Operator order is identical on both sides.

Original provider ZIPs downloaded; metadata digests and sizes recorded below. Independent byte rehash and permanent repository custody pending.

| Artifact | Bytes | Provider SHA256 |
|---|---:|---|
| [RED 16117509469](https://github.com/etblink/math/actions/runs/47948144855/artifacts/16117509469) | 23213 | 6084da8d45872305a55ad3cb765fea687da496c55e4623b6caefb1bd097b5cd1 |
| [Dependencies 16118447648](https://github.com/etblink/math/actions/runs/47948144855/artifacts/16118447648) | 22284 | 39ba00137e25e1be68c96a538b009bfaba852c919a6e9eae6e791c3bd41d740b |

R2 adds precisely one explicit rewrite, rw [mul_comm (O l j) (O k j)], after the existing scalar-multiplication simplification in mixed_pair_middle. No Fock operator factor is commuted. All original statements, hypotheses, source definitions, imports, independent audit, dependency pins, and computational budgets retained. Native blob 2cfb4255b10191010386c8e0119de45e23df528b; independent audit unchanged 4675572f7d0e7111af120a215d3825c9ad4e4701. Native CI pending.
