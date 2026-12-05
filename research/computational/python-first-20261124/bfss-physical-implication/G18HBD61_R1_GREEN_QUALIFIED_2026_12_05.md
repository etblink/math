# G18HBD61 R1 GREEN_QUALIFIED — original all-angle smooth-column covariance

December 5, 2026 Pacific. [Run 47504557467](https://github.com/etblink/math/actions/runs/47504557467), attempt 1, job 145625823657, exact tested main commit 4e0a66bfd1d8690b94f6b3def4739f88982d0397. All steps succeeded; 9,354 dependency jobs completed. Native source compiled to a fresh olean; independent consumer passed; qualification sentinel BFSS_G18HBD61_ALL_ANGLES_SOURCE_INDEPENDENT_STRICT_GREEN. Native olean SHA-256 5692b327d057f9b1cf4156fa591ea3bf4a6a01ebc87f15971002b49936c858ac.

Both reported theorem roots depend only on propext, Classical.choice, Quot.sound; no sorryAx:

- FCP.BFSSP3AuxHardyG18HBD61.pairedPlaneColumn_pointwise
- FCP.BFSSP3AuxHardyG18HBD61Independent.original_paired_plane_zero_all_angles

Native blob bf478a92ab4aede3fce050aa5b631da4596a8e97; consumer 5a0e101fb3262f7e0e6dbf5d6d2d9dc188f4f1ec; workflow a018f246d5ec54e6fee3bdd8a24aa8db4afb5863.

## Scope

For a smooth spinor column intertwining the original paired compact action in L², the actual pointwise orbital/fiber action equals the finite spin-column combination for every real angle and original star plane (i,8), i≠8. The independent consumer checks the literal (0,8) plane at arbitrary angle. This exposes the previously private G18HBD46 proof; no new physical hypothesis is introduced. It does not prove differentiability, the non-star-plane transport, the four-plane eigenvalue, compression, graph-limit transfer or physical existence.

## Evidence custody

[Decoded job log](G18HBD61_R1_original_job_145625823657.log), Git blob 8e03148faf466413d3dbe75ac8e0aa1d9c194fec. Provider artifact metadata independently queried; binary ZIP contents and CRCs have not been independently downloaded or checked in this receipt. Provider expiration January 4, 2027 UTC.

| Artifact | Bytes | Provider SHA-256 |
|---|---:|---|
| [15926849453 qualification](https://github.com/etblink/math/actions/runs/47504557467/artifacts/15926849453) | 49730 | 0e7cb02437532baefce137a455fb4f960599180ca955c53dd5149af10ee846b2 |
| [15927775354 dependencies](https://github.com/etblink/math/actions/runs/47504557467/artifacts/15927775354) | 48115 | 4ac3a51325b2f926d25451b8b11255c47197e308ac8b988cfedf434cae28f2a6 |

## Next obligation

G18HBD62 proposed scope: source-exact differentiation at angle zero of the original star-plane action. First isolate the orbital and fiber derivatives and spin coefficient derivative; verify row/sign conventions from G18HBD8 and the planeK normalization. Combine by the chain/product rules using G18HBD61; avoid unfolding the entire compact action or recomputing Haar averaging. The non-star-plane conjugation/commutator transport and finite spin highest-weight vector remain separate obligations. No new Lean source or workflow is staged by this receipt. Physical endpoint remains AUDITED_COMPUTER_ASSISTED_ARGUMENT; G18HBD60 named mixed inequality is conditional on the original generator eigenvalue and ninth-axis moment.
