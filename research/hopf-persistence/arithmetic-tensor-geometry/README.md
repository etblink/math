# Arithmetic tensor geometry — first investigation boundary (ATG-01–07)

2026-12-13. Internal analytical research and bounded exact replays, not Lean-qualified. Canonical consolidation of [M4 issue #8](https://github.com/etblink/math/issues/8); original comments retained. [Intake](../ATG_INTAKE_01_2026_12_13.md). Pinned upstream manuscript 0a7d702ba75db81ba09de7600adeefcd637588c1, TeX blob 0a77d073455e0aad605714aed0fc009598b633a6. The general ATG results used remain conditional on their stated hypotheses and are outside family 382 Comparator coverage; no full independent manuscript audit. No Lean imports.

| Record | Result | Scope |
|---|---|---|
| [01](ATG-01-06_EVIDENCE.md#atg-01--two-site-projector-obstruction-and-integral-image-index-2026-12-13) | Integral projector index | marked lattice, not ordinary tensor rank |
| 02 | Binary multiplication algebra and rank flag | all four Hopf cases; rank rule m<=3; not rational modular invariant |
| 03 | Odd-prime strata and determinant separation | exact rational equivalence vs planar cost |
| 04 | Paired multiplication tensor cross-cut obstruction | conditional application of manuscript rank monotonicity |
| 05 | Full nine-gamma four-spinor tensor and Hopf recovery | diagonal simultaneous stabilizer; not independent-leg stabilizer |
| 06 | Gauge-invariant two-copy/postprocessed readout and stable cut signature | prepared channel; no general physical claim |
| [07](ATG-07_SINGLE_COPY_READOUT.md) | Fixed single-copy readout | isotropic prepared channel; exact initial and conditional asymptotic |

## Adversarial scope review
Classical inputs: normed multiplication, Clifford-word basis and sandwich eigenvalues (already in GammaWords.lean), Clifford-system stabilizer/Hopf structure ([Boydon–Piccinni](https://link.springer.com/article/10.1007/s12188-020-00229-5), [Spin(9) in octonionic geometry](https://www.mdpi.com/2075-1680/7/4/72)), Slater Wick covariance ([Fresta–Porta–Schlein](https://link.springer.com/article/10.1007/s00220-025-05393-4)), standard slice-rank and tensor complexity techniques. No priority claim for any elementary lemma, arithmetic rank or readout formula. Targeted literature check, not exhaustive prior-art review. Prior ATG-01–06 exact replay statements are preserved as originally recorded; not all rerun in this consolidation. ATG-07 independently executed in this turn. A finite-extension descent does not imply exact rational local equivalence. Finite-field distinctions need not survive division by primes; equal planar values need not imply tensor equivalence. Pairing output legs adds structure; cannot infer original three-leg modular inequivalence from four-leg contraction. ATG-06 rank stability uses the Gram rank-at-most-nine structure; do NOT claim the ATG-07 raw noisy tensor has rank exactly nine just from convergence. The exact arithmetic determinant and Smith invariants are properties of marked integral tensors, not protected under arbitrary real perturbation. Isotropy readout is not a no-go for all anisotropic observable designs. ART remains analytical, not fully formalized. Preserve AH5-B.

## Typed research connections
- REUSES: [AH2](../arithmetic-hopf/2026-12-04/AH2_ODD_AND_DYADIC_E1_CLASSIFICATION_2026_12_04.md), [AH4-A](../arithmetic-hopf/2026-12-04/AH4A_SCALAR_ZETA_HEIGHT_AND_READOUT_OBSTRUCTION_2026_12_04.md), [AH4-C4](../arithmetic-hopf/2026-12-04/AH4C4_DEGREE8_PLANE_HARMONIC_AND_WEIGHT24_SHIMURA_2026_12_04.md). ATG-02 gives contraction-rank interpretation of existing marked harmonic coefficients; no new modular form.
- LIMITS: [AH5-B](../arithmetic-hopf/2026-12-04/AH5B_LATTICE_SELECTION_OBSTRUCTIONS_AND_DIRECTIONAL_LIMITS_2026_12_04.md). No equivariant physical lattice, no implication for RH.
- REUSES/EXTENDS: [ART-L0CD](../HPCART_L0CD_ANALYTICAL_READOUT_AUDIT_2026_12_04.md), [ART v0.3](../HPCART_V0_3_ALL_TIME_TRANSFER_AND_PERSISTENCE_2026_12_04.md), qualified L0B3B and preserved formal L0C1 RED; fixed isotropic observable and prepared-channel tensor recovery.
- MOTIVATES: [IBI](../../incidence-before-identity/), [quantum information](../../quantum-information/); relational tensor recovers symmetry/geometry, and CAR correlations distinguish copy versus single-copy readout. These are research links, not logical implications for philosophy or physical unification.
- CONDITIONAL_EXTERNAL_DEPENDENCY: pinned ATG modular rank monotonicity and price transport. No imports or independent proof of general ATG.
- See [ATG-01–06 evidence archive](ATG-01-06_EVIDENCE.md) for original source references, computations and exact limitations.

Stop at this boundary; M4 stays open. Next broad forward target (deferred): a typed notion of relational persistence under specified morphisms, scales and physical dynamics; not a conjecture proven here. Full generated knowledge-network index regeneration deferred to scoped housekeeping; this local canonical index supplies explicit typed edges without changing Lean or active proof machinery. M1 remains primary.
