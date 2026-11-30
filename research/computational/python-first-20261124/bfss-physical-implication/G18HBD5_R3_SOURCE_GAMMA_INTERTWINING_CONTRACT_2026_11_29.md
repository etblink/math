# G18HBD5 R3 typed independent gamma check

November 29, 2026 Pacific. Baseline `ae3ed04805a1f466a8a211dc78ebc4d009eeed15`. **STAGED_UNTESTED.** The [R2 diagnosis](G18HBD5_R2_RED_DIAGNOSIS_2026_11_29.md) records the successful native build and the independent elaboration failure. The [R2 contract](G18HBD5_R2_SOURCE_GAMMA_INTERTWINING_CONTRACT_2026_11_29.md) records the production proof repairs.

The independent check still writes the exact elementary-matrix difference `Eᵢ₈ − E₈ᵢ` and the original paired gamma entries. It now supplies the scaled spatial coefficient as a typed square matrix before taking the exponential. An explicit change of goal checks definitional agreement with the production coefficient and gamma family before applying the theorem. The independent declaration uses the production matrix norm scope and a local recursion bound.

The R2 production source remains at blob `95b83a9f3b8f021e0b624482ce58b6ddf169d5b6`. The R3 consumer blob is `a6f597d06704aad6578cb52b28d687045a2a53ca`. The [manual workflow](../../../../.github/workflows/bfss-g18hbd5-source-gamma-intertwining-strict.yml) requires the exact main SHA, 53 frozen pins, the same native source and independent consumer checks, and three exact allowed-only axiom reports.
