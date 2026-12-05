# G18HBD60 integral R2 failure and integral R3 contract

December 4, 2026 Pacific. [Run 47471999528](https://github.com/etblink/math/actions/runs/47471999528), attempt 1, job 145522531882, tested `7d4284c53dfb17dc54cd0e8d7d9f44d38efc1178`. Disposition: **Integral R2 RED at native compilation**.

The preflight and all 9,112 dependency jobs passed. The first Lean error at line 83 of the native source was a coercion mismatch. The expected type put the real-to-complex coercion inside the Bochner integral, while `integral_complex_ofReal` places it outside the real integral. Lean then reported a dependent mismatch when taking the real part at line 86. Native compilation ultimately reached its wall-clock limit (exit 124), with no report for the diagonal root. The paired consumer was skipped.

## Integral R3

The retry keeps the same integrated diagonal theorem and independent paired consumer. Its scalar helper applies `Complex.ofReal` explicitly to the real integral so Lean elaborates the integral in the real codomain. The calculation names `Complex.ofReal_re` to remove the embedding after applying `Complex.re`. The conditional R3 pointwise donor, the original cutoff integrability argument, the reciprocal norm identity, and the native time limit are preserved.

| Input | Git blob |
| --- | --- |
| Integral R3 source | `99c36dfacd4385cdb00d9bbe2bcf060ac532efd9` |
| Integral R3 paired consumer | `0167d81e05f3aafc52bb4c75123d2fbab7fd13b9` |
| Qualified pointwise donor | `bc029b590bd9e5157a3a8276d2fc9193bb7960b9` |

The original ZIP archives matched their provider sizes and SHA-256 digests and passed ZIP integrity checks.

- [Integral R2 native RED archive](run-evidence/G18HBD60_INTEGRAL_R2_RED_47471999528.zip), artifact 15912478522, 17,104 bytes, SHA-256 `d830e912dc58e95f77875aaa821055828b2658c2d1b7af9ec7cd4b44befe6811`.
- [Integral R2 dependency archive](run-evidence/G18HBD60_INTEGRAL_R2_DEPENDENCIES_47471999528.zip), artifact 15912792816, 15,920 bytes, SHA-256 `7b30c7245e3d6e1aa89756dbdf66943ba85f88755622e485fc6382f869312716`.

The Integral R3 candidate awaits native qualification. Its scope is the integrated diagonal pairing under the literal generator premise. The mixed estimate and source derivation of the generator premise are separate obligations.
