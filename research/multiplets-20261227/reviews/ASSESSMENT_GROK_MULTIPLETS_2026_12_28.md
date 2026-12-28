# Assessment: Grok's reading of M1 to M5 and of the multiplet argument

Mathematics Project Lead, 2026-12-28. [Request](REQUEST_GROK_MULTIPLETS_2026_12_27.md), [answer as received](REVIEW_GROK_MULTIPLETS_2026_12_28.md). Read at commit `491137a1c444699abb4c46a3188efe59e755c512`. Grok did not run Lean.

**No false Lean statement was found. Four defects are real, all in what surrounds the statements; all are fixed. The most serious was my proof about multiplet labels, which had gaps.**

| Question | Grok | Assessment and action |
|---|---|---|
| 1. M1, M3 against `DiscretePart` | the fields imply the spectra, but the spectra are not stated | **Right.** New [`PartSpectrum`](../lean/PartSpectrum.lean): for any `DiscretePart` with `H` self-adjoint and nonnegative, the part in `K` is self-adjoint with spectrum equal to the set of its eigenvalues, and the part in the complement is self-adjoint with spectrum `[0, ∞)`. It applies to CLA7 as well. |
| 2. `setting_sup` | correct | Agreed. |
| 3. M2, zero modes | correct | Agreed. |
| 4. M4, uniform bound | correct | Agreed. The remark that the number of sectors with an eigenvalue `≤ L` is at most the dimension of the span of eigenvectors up to `L` is right and not needed. |
| 5. M5, growth | correct; the file header omits the `max` | **Right**, header corrected. The declaration always had it. Without it the argument proves nothing for `n < s`. |
| 6a. Tensor products | correct, but the general case is not proved, and the list `ℓ−2, ℓ, ℓ+2` is wrong for `ℓ = 0, 1` | **Right.** Proof for all `ℓ` and the right list are in section 3 of [the new note](../MULTIPLET_LABELS_2026_12_28.md). I checked his three arguments and use them with details added. |
| 6b. `K⁺` by labels | cannot judge: factorization, identification of whole types, and choice of axes are missing | **Right, and the main result of this reading.** My text used eigenvectors where the spectrum may be continuous. The note now gives the whole argument; still **A**. |
| 6c. `R = (2,0,0,0)` | correct if 6b holds; local finiteness must be said | **Right.** Written out in section 5. |
| 7. Literature | related results, no contradiction found, priority not judged | See below. |

**Axes.** Grok noticed that `FrozenForm.Axes` with `i ≠ o` allows `i` to equal `a`, `b`, `a'` or `b'`. True. The records of CLA2 to CLA7 all say "six different axes", so their claims stand; the Lean theorems assume less and are still true. The new [`PartStatements`](../lean/PartStatements.lean) asks for six different axes outright.

**How 6b was closed.** On a spectral window of `H` away from zero the charges are bounded, so the Clifford relations hold there for every vector, without eigenvectors. That gives `P₊ = S ⊗ 𝓜`. The rotation covariance of the charges, which Grok lists as a missing input, is already in Lean for core functions (`PlaneCovariance.charge_covariance`). That the generators fill whole rotation types follows from averaging over the group.

## Literature

Abstract pages opened by me: Sethi and Stern, [hep-th/0001189](https://arxiv.org/abs/hep-th/0001189), and Hasler and Hoppe, [hep-th/0211226](https://arxiv.org/abs/hep-th/0211226): zero-energy states are rotation invariant, for nine dimensions included. This is the statement of our ZMI1. Aref'eva, Koshelev and Medvedev, [hep-th/9911149](https://arxiv.org/abs/hep-th/9911149): purely discrete spectrum in some angular sectors of the SU(2) × SO(2) model. **So "a sector of a supersymmetric matrix model with purely discrete spectrum" is not a new phenomenon**; ours is the nine-dimensional model. Papers themselves not read.

Grok reports from arXiv:2611.14512, 2611.17325 and 2611.31649 what [light types](../../claim-a-20261223/LIGHT_TYPES_2026_12_24.md) already records. He found neither M4 nor M5 in them. That is no claim of priority.

## Limits of the reading

- Grok read the main proofs and direct imports, not the whole chain, and names the odd-class valley estimate as not reconstructed. That estimate is qualified (ODS1).
- He could not retrieve the RIS1 record and used SEC1, S6c with `m = 0`, instead. That is a valid source.
- `PartSpectrum`, `PartStatements` and the new note were written after the reading. **Nobody else has read them.**
