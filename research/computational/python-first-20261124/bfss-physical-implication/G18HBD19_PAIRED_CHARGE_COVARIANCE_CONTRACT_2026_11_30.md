# G18HBD19 full paired charge covariance contract

November 30, 2026 Pacific. Baseline `1b27517dd6fea2564c7a4c5a79122f58eeabf30e`. **STAGED_UNTESTED.** The [kinetic qualification](G18HBD15_R5_GREEN_QUALIFIED_2026_11_30.md) supplies the literal charge split and the kinetic covariance. The [potential qualification](G18HBD18_R5_GREEN_QUALIFIED_2026_11_30.md) supplies covariance of the second summand.

G18HBD19 applies the split directly to `pairedAlgebraData.charge` and uses linearity to add the verified identities. The resulting operator identity has the same forward plane action and spin coefficients as the two summand identities, for `i ≠ 8`, real `t`, and original paired smooth-core inputs. The independent consumer reconstructs the original charge from its two checked source summands, proves its agreement at variable rank, and checks the paired specialization. The next mathematical step is transfer to the closed charge domain.

Candidate source blob `1e26c734ffbb7245ea3c695ac22450b328624338` and consumer blob `ef6b368e5b7daba432bfd13439c77e7245852c28`. The [strict workflow](../../../../.github/workflows/bfss-g18hbd19-paired-charge-covariance-strict.yml) checks the exact main SHA, 149 frozen pins, the three-entry blob manifest, native source, independent consumer and two named axiom reports.
