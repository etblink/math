# G18HBD60 R2 regulated diagonal pairing candidate

December 4, 2026 Pacific. Baseline `2656290d6cf13119d1167be1bb75dec1b8feab43` on `main`. Status: staged candidate, strict qualification pending.

[Run 47272229441](https://github.com/etblink/math/actions/runs/47272229441) passed R1 preflight and built its exact imports. The job record stops at native compilation, before the independent consumer. The compile log was unavailable on retrieval. The cause and earliest failing declaration are unverified. The historical R1 files and result are preserved.

## Exact scope

R2 isolates the original diagonal pairing equality under the pointwise equation `Jf = 2f`. The regulated anticommutator pairs to twice the reciprocal mass plus the real literal cutoff integral. The independent original paired consumer checks the sign and normalization by subtracting that cutoff from the existing mixed Hilbert pairing and recovering twice the reciprocal mass.

The integrability proof follows G18HBD41's pointwise decomposition into a finite sum of weighted smooth-core pairings, with an explicit integrability witness for every summand. The checked donor keeps its existing blob. The focused module emits declaration checks at the decomposition, integrability and scalar integration boundaries. The existing G18HBD60 R1 mixed estimate, the source proof of `Jf = 2f`, the individual Hardy estimates and the closed-domain transfer retain their recorded statuses.

| Item | Blob |
| --- | --- |
| Native diagonal module | `903076f603bb1980f5d4ca3c93c41a33c5d3f8d3` |
| Independent paired consumer | `40d875fef564cb501230ece6d1fe149311ae1a05` |
| G18HBD41 donor | `a464f1cd56e6445db636ec0cc471881c8143603f` |

The manually dispatched strict workflow checks the exact approved candidate SHA on `main`, its parent and frozen Lean dependencies. It compiles the isolated module, checks the independent consumer, and requires exact reports for both named roots with only the project-permitted axioms. Dependency evidence is uploaded before native compilation and run evidence is uploaded on job completion. The strict sentinel is `BFSS_G18HBD60R2_SOURCE_INDEPENDENT_STRICT_GREEN`.

The staging review checked the donor statements, pinned Mathlib integrability signatures, frozen diff and workflow scripts. The session did not run the native Lean build.
