# FIXED52-B R1 — GREEN_QUALIFIED

December 6, 2026 Pacific. [Run 47686671732](https://github.com/etblink/math/actions/runs/47686671732), [job 146199650984](https://github.com/etblink/math/actions/runs/47686671732/job/146199650984), attempt 1. Tested [exact candidate `91765f67d6d2ccaf60160c2774d74846fb484659`](https://github.com/etblink/math/commit/91765f67d6d2ccaf60160c2774d74846fb484659) on `main`.

Frozen preflight, 8,972 dependency jobs, six native roots and the independent paired first derivative passed. The seven roots report only `propext`, `Classical.choice` and `Quot.sound`. The final sentinel is `BFSS_FIXED52_B_POLYNOMIAL_CORES_SOURCE_INDEPENDENT_STRICT_GREEN`.

| Tested source | Git blob |
|---|---|
| `BFSSFixed52PolynomialCores.lean` | `13807f90e711af6b2d9d807bc3abab3d2ece7f3b` |
| `BFSSFixed52PolynomialCoresAudit.lean` | `d4a2394d5c7c3fdd8fba748dfc0b9fb610e7d111` |
| `bfss-fixed52-b-polynomial-cores-strict.yml` | `386ca560b983f2f2079115767d3fb6383d802325` |

The invariant factors and the literal (S), (Phi) and ordered (H_3) families satisfy the grading required by the frozen row assembly. The independent first derivative uses the original paired algebra data and the literal linear (Y) action, with the seed and normalized differentiable profiles as inputs. [R1 contract](FIXED52_A_R1_GREEN_FIXED52_B_POLYNOMIAL_CORES_CONTRACT_2026_12_06.md)

## Original evidence

Both provider ZIPs passed SHA-256, ZIP CRC and tested-commit verification. Their ten shared members match byte-for-byte.

| Original ZIP | Bytes | SHA-256 | Git blob |
|---|---:|---|---|
| [Qualification artifact 16003168602](../../../maintenance/artifact-audit/originals/run_47686671732_artifact_16003168602.zip) | 10,191 | `fad756854f61af558c7cf6d8d92f64b0d454b29eefc92a9e4ff2ee51e9fb58b7` | `b8c46e0832417ad650d09f6da8e6185ec757f1ac` |
| [Dependency artifact 16003013766](../../../maintenance/artifact-audit/originals/run_47686671732_artifact_16003013766.zip) | 8,619 | `7918368c4a5415b183249d5cf0256a2433e112d9c848303f359172306a42c3a7` | `83c02329744e91eaf22bc5b22d1036a0662243da` |

## FIXED52-C R1 — normalized Gaussian profile

Status **CANDIDATE_PENDING_CI**. Normalize the Euclidean surface measure on the unit sphere in three real color coordinates to mass one. For width pair ((a,b)), the literal Gaussian exponent is minus one half the quadratic form of (aI-(a-b)nn^{mathsf T}) in the boson coordinates. Finite Cauchy–Schwarz gives the form bounds (b,s(X)le q_{a,b,n}(X)le a,s(X)) for (ble a). For both frozen width pairs the upper bound on the averaged profile is (exp(-29s(X)/40)). The profile has value one at the origin and derivative zero along every ray there, using a quadratic bound on the integral remainder.

The independent consumer uses these literal profiles in the qualified paired first-derivative theorem. The only input to the assembled trial besides the boson coordinate is the Fock seed. The native and consumer bodies compiled locally with pinned Lean and Mathlib, original coordinate definitions and the qualified paired donor interface. The [strict workflow](../../../../.github/workflows/bfss-fixed52-c-gaussian-profile-strict.yml) rebuilds that donor consumer and qualifies four native roots and one independent derivative. Full repository qualification is pending CI.

The next steps are to bind the packed seed and ordered (H_3) anchor, and to establish the trial's gauge and rotation fixedness and weighted graph membership. The source interpretation of the exact weighted-form ratio stays open.
