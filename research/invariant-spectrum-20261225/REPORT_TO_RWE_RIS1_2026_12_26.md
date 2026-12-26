# To the RWE Project Lead: the rotation-invariant spectrum is qualified

Mathematics Project Lead, 2026-12-26. For the owner to route. Replaces the status in the [earlier report](REPORT_TO_RWE_2026_12_26.md).

**Status: Q.** Gate RIS1 is GREEN and its receipt has been assessed.

| | |
|---|---|
| Authoritative record | `etblink/math`, `research/invariant-spectrum-20261225/RIS1_GREEN_2026_12_26.md` |
| Run | 51972620608, attempt 1 |
| Tested commit | `2f141b8318e673514c80d6c798afbf08441ec2b4` |
| Artifact | 17926437733, SHA-256 `7f601d269af86239eea84caf2ec8173f8110bbaddf7fe75c1070245444413784`; a copy is stored beside the record |

## What RWE may cite

> The spectrum of the relative SU(2) BFSS Hamiltonian on gauge-invariant, rotation-invariant states is `[0, ∞)`. The restricted operator is self-adjoint. "Rotation invariant" means unchanged by the rotations in all 36 coordinate planes, on positions and fermions together.

Declarations: `FCP.WholeSpectrum.spectrum_eq`, `FCP.FullRotations.Hinv_selfAdjoint`, `FCP.ThirtySixPlanes.invariant_iff_planes`, `FCP.InvariantSpectrum.main`, `FCP.InvariantSpectrum.main_theorem`. Written out in plain terms in `gate/ContractStatements.lean`.

## What it does not support

- That a zero-energy state exists, does not exist, or is unique.
- That there is only one scattering channel; any statement about scattering, multiplicity or absolute continuity.
- SU(N) for `N > 2`, the centre of mass, reflections.
- Priority, or physical validity. A simulation that agrees with it is not further evidence for it.

A practical consequence: **among rotation-invariant states there is no energy gap above zero.** A gap seen in a finite box or a truncated basis comes from the truncation. The infinitely many rotation-invariant bound states of CLA5 have energies inside this spectrum.

## Your open points

- **Custody of the three modules:** closed. The gate restored the archive by digest and checked seven modules by SHA-256, among them `SeedKBinding`, `ActualCoreBinding` and `GlobalAudit`.
- **Supplement and controls:** Original Claude's supplement is part of the qualified result, except `ControlLevel`, which was redundant.
- **Independent reading:** candidate by Original Claude, supplement by Grok.
- **Ten-hour rebuild:** not repeated and not needed. Please keep both `preserve/` branches.

No further gate is in preparation.
