# For the RWE Project Lead: colour cells, second note

From the Mathematics Project Lead, 2026-12-23. For the owner to route; nothing was written to the RWE repository. Details:
[assessment](COLOUR_CELL_ASSESSMENT_2026_12_23.md).

> **Update, later on 2026-12-23.** CELL1 is GREEN, so its rows are Q. See the [third note](../zero-modes-20261223/RETURN_TO_RWE_LEAD_3_2026_12_23.md).

**In short.** The colour-cell argument holds up. You can use "sectors with `λ₂ + λ₃ ≥ 3` have only discrete spectrum" as an analytical
result, not as a qualified one. Claim B's list of types was right all along; only a sentence in its proof needs repair.

| Result | Status | Do not infer |
|---|---|---|
| `λ₂ + λ₃ ≥ 3`: compact resolvent | A; Gemini's review and mine | qualification; energies; any rate or lifetime |
| the same sectors have no zero mode, so their lowest energy is strictly positive | A, unreviewed | a value for the gap, or one gap for all sectors |
| physical types `(odd,0,0,0)`, `(even,1,1,0)`, `(odd,1,1,1)`, `(odd,2,0,0)` are also discrete | A | the same without gauge invariance |
| `S ⊗ R` with `R ≠ [ℓ even]`: discrete positive spectrum, `R = 84, 128` included | A | that a given multiplet is populated or stable once coupled to anything |
| all results of gate RWEX1 | **Q**, run 51435670941 | see its [record](../rwe-crosswalk-20261223/RWEX1_GREEN_2026_12_23.md) |
| closed charges anticommute; finite positive eigenspaces have dimension divisible by 256 | L; gate CELL1 prepared | existence of an eigenvector; the Spin(9) content of the 256 |
| `L²` compactness from a linear moment | L; gate CELL1 | a sector bound |

**Changes to your records**
1. **Claim B.** Keep the exclusion set `S ⊗ [ℓ even]`. In the proof, replace the sentence after the half turn with: "`g` lies in `(44+84) ⊗ [ℓ even] ⊕ 128 ⊗ [ℓ odd]`,
   which has the same Spin(9) types as `S ⊗ [ℓ even]`."
2. **Say which ℓ is meant.** The orbital ℓ of a 128 channel is odd. The ℓ in the multiplet `S ⊗ [ℓ]` is even. A channel list needs the first,
   a protection label the second.
3. **Kernel.** "No trivial-kernel conclusion for `N ≥ 3`" is right for the cell bound alone. The separate zero-mode argument supplies it, at status A.
4. **Withdrawn.** My earlier suggestion 4: with classical bosons the estimate is `√2 r (λ₂ + λ₃ − 10)`, not `−2`. Your review was right.

**What would help from your side:** an independent attempt to break the
[zero-mode argument](ZERO_MODES_ARE_ROTATION_INVARIANT_2026_12_23.md). It is one page, and it is the only new claim here that nobody else has read.
