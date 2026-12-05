# G18HBD60 R2 native timeout and R3 pointwise contract

December 4, 2026 Pacific. [Run 47463869092](https://github.com/etblink/math/actions/runs/47463869092), attempt 1, job 145495714447, tested `1b2624d08b172b9efdb8d3d63e7906d9afd788c5`. Disposition: **R2 RED at native compilation**.

The repaired preflight passed and all 9,111 dependency jobs completed. Native compilation reached declaration checks for `cutoffValue_pair`, `cutoff_inner_integrable`, `eigen_inner` and `integral_complex_split`. The last declaration check preceded the integrated diagonal theorem. The native command reached the 150-second limit (exit 124) with no Lean error or root axiom report. The independent consumer was skipped. The first unverified declaration is the integrated diagonal equality. The log does not identify the tactic that stalled inside it.

## R3 scope

R3 isolates the literal pointwise substitution of `Jf(x) = 2f(x)`. It makes the source sum explicit in a small definitional lemma and uses typed congruence to carry the eigenvalue through the weighted fermion pairing. The independent original paired consumer subtracts the cutoff at the same point and checks the remaining scalar normalization. The preflight is pinned to the new candidate on `main`, compares the frozen Lean dependencies to the parent and records the Actions workflow identity.

This gate excludes integration, the weighted mass identification, and the mixed Hardy inequality. The original R2 files remain as evidence. R3 uses the same 150-second native limit and two named axiom reports. It gives no qualification to the integrated estimate or to the eigenvalue premise on actual second-charge columns.

| Item | Git blob |
| --- | --- |
| Pointwise source | `bc029b590bd9e5157a3a8276d2fc9193bb7960b9` |
| Independent paired consumer | `737c1cdb6577927b1dab5c50e8aeae807214e431` |
| G18HBD38 weighted pairing | `720546bea0b284322916ae61933ef63a60a9dd80` |
| G18HBD41 cutoff correction | `a464f1cd56e6445db636ec0cc471881c8143603f` |

Both original ZIP archives were downloaded, matched against provider size and SHA-256, and passed ZIP integrity checks.

- [R2 native RED archive](run-evidence/G18HBD60_R2_NATIVE_RED_47463869092.zip), artifact 15909531502, 17,050 bytes, SHA-256 `ae52b9e38cc98418ee80d4cd804be79b450f1aa39ab2c39f79bb44357dba97de`.
- [R2 dependencies archive](run-evidence/G18HBD60_R2_DEPENDENCIES_47463869092.zip), artifact 15909670533, 16,039 bytes, SHA-256 `330d150beea96fbd60905a5ae11f203a9542174400c046395025b7bf25d408bd`.

R3 is staged pending strict qualification. The local review checks preflight and receipt handling without recompiling the native Lean source.
