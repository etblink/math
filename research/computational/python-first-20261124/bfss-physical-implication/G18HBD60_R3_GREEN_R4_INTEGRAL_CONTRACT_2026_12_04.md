# G18HBD60 R3 strict green and R4 integration candidate

December 4, 2026 Pacific. R3 **GREEN_QUALIFIED** on [run 47466264748](https://github.com/etblink/math/actions/runs/47466264748), attempt 1, job 145503733937, tested `0879fbe3928504822e8d1f9aad4723f0c4f28d80`.

Frozen preflight, 9,111 dependency jobs, native compilation and the independent consumer passed. Both named roots report only `propext`, `Classical.choice` and `Quot.sound`. The sentinel is `BFSS_G18HBD60R3_SOURCE_INDEPENDENT_STRICT_GREEN`. The native olean SHA-256 is `2358cfa20430faac3eaff3fecba5757174cebb9e1e1edf0860e2f46414b85b96`. Both original archives passed ZIP integrity and matched the provider sizes and SHA-256 digests.

- [Green run archive](run-evidence/G18HBD60_R3_GREEN_47466264748.zip), artifact 15910360973, 17,540 bytes, SHA-256 `d960f10787f0bcb8d8f5750f892a061a6b48b2c29d9c8d9571071bbd184f44c6`.
- [Dependency archive](run-evidence/G18HBD60_R3_DEPENDENCIES_47466264748.zip), artifact 15910221672, 15,711 bytes, SHA-256 `3e8db68fffd31c6302d7bc154798ed7c5f3542f36940c24c8ef937de2e67a150`.

The exact R3 roots are `originalRegulatedEigenTwo_pointwise` and `original_paired_pointwise_cutoff_sub_eq`. They qualify the pointwise source pairing and the cutoff sign under the literal generator equation.

## R4 contract

R4 uses the qualified R3 root directly for the integrand equality, moves scalar integration and the real-part computation into a generic lemma, and uses the qualified G18HBD36 reciprocal norm identity to identify the integral of the mass term. The paired consumer checks the resulting subtraction in the original Hilbert pairing. The cutoff integrability proof follows the R2 declaration that compiled before the R2 timeout.

| Candidate or donor | Git blob |
| --- | --- |
| R4 integrated diagonal source | `ae36ba2d5e4d5857312b05f87374fa1bd3afd9ed` |
| R4 paired consumer | `9ec6dc6e925dcb093d4a0610d594a150b1577e34` |
| R3 pointwise source | `bc029b590bd9e5157a3a8276d2fc9193bb7960b9` |

R4 is staged for manual strict qualification with the existing native time limit. Its target is the integrated diagonal equality given the literal pointwise premise. The mixed estimate and source derivation of that premise are subsequent obligations.
