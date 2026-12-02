# G18HBD40 R1 RED diagnosis

[Run #46948851158, attempt 1](https://github.com/etblink/math/actions/runs/46948851158), tested `523674d980ab67f3b2c55c3ad6663c654c4f8a4b` on `main`. The exact preflight passed. All 9,109 dependency build jobs completed and the dependency checkpoint was uploaded. Native compilation then exited with code 1 after Lean reported one error:

```text
P3AuxHardyG18HBD40RegulatedXiTauBound.lean:33:40: error(lean.unknownIdentifier): Unknown identifier `regulatedHardyWeight_contDiff`
```

The theorem belongs to `FCP.BFSSP3AuxHardyG18HBD37`, which is imported transitively through G18HBD39. G18HBD40 R1 used the theorem's short name without opening its namespace. Both native reports inherited `sorryAx` from the failed definition. The independent consumer did not run. This was a deterministic name-resolution error.

| Evidence | Artifact ID | ZIP SHA-256 |
| --- | --- | --- |
| [Dependency checkpoint](https://github.com/etblink/math/actions/runs/46948851158/artifacts/15645015989) | 15645015989 | `a1ecb7089c299c277fc95603dddf1c3f7f580d87493f9d597134f606e8792478` |
| [Final RED evidence](https://github.com/etblink/math/actions/runs/46948851158/artifacts/15642099959) | 15642099959 | `210bcac121608360333cfe34ab004e42a6c128c3ad3c6bb6ff38fd93ad365d26` |

R2 qualifies the theorem name at the point of use and retains the same native roots, independent consumer, and strict checks.
