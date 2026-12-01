# G18HBD28 R2 original paired native charge-column transport

November 30, 2026 Pacific. Baseline `051a49a6fa95c8a0e58ea67c20a7535b064e2e40`. **STAGED_UNTESTED.** [R1 diagnosis](G18HBD28_R1_RED_DIAGNOSIS_2026_11_30.md).

The source and independent consumer now use `(T₀).domain` to project the domain of the original physical Hilbert charge column. The requested domain witnesses and output identities are those of the [R1 contract](G18HBD28_PAIRED_NATIVE_CHARGE_COLUMN_TRANSPORT_CONTRACT_2026_11_30.md). Both directions and all sixteen source outputs are checked under the existing Lean settings.

Native source blob `7caa136c3afbf0ea6169a8c5e204321b1a7c2cc2`. Independent consumer blob `bdee9182fd503b885d95993e0c4b4e51e0983dab`. The [strict workflow](../../../../.github/workflows/bfss-g18hbd28-paired-native-charge-column-transport-strict.yml) checks the exact manual candidate SHA and 242 frozen pins and requires all three axiom reports.
