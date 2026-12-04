# G18HBD56 R1 joint graph Haar estimate candidate contract

December 3, 2026 Pacific. Baseline `1e969d54eacb29f5e15247f191e7f6dc16023912` on `etblink/math:main`. The [G18HBD55 R1 qualification](G18HBD55_R1_GREEN_QUALIFIED_2026_12_03.md) establishes the whole joint graph average and identifies its input with the original spin-column average.

The candidate bounds the distance between two whole graph averages in the existing maximum coordinate norm by 256 times the distance between their seed columns. The full-L² rotation preserves the norm. Unitarity bounds each real spin entry by one. The inner and outer sums each contribute at most sixteen, and the Haar probability measure preserves the uniform bound after integration. The independent consumer checks the estimate on the input and every charge-output coordinate.

The focused checks compiled the native proof and separate consumer with Lean 4.34.1 and pinned Mathlib, using the G18HBD47 and G18HBD55 proof bodies with simplified BFSS carriers. Strict native qualification awaits the original import build. Identification with the literal charges of the invariant smooth representatives and the resulting second-charge approximation are subsequent obligations.

| Item | Git blob |
| --- | --- |
| Native source | `a8e8747f015ea1b4277669c8f942fa4742fbb8d9` |
| Independent consumer | `914e1649e56baaf1f19bd28f2a7652c8c314a21a` |
| Manual strict workflow | `6f6c81ebfd27dc3761c696b3e3521b647119edcf` |

The workflow verifies the exact approved candidate on `main`, its baseline parent, the frozen Lean tree, source pins and both named axiom reports.
