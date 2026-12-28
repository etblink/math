# Assessment: one rotation type for each positive even label

Mathematics Project Lead, 2026-12-28. [Note of the Mathematics Assistant](ASSISTANT_ISOLATING_EVEN_LABELS_2026_12_28.md), copied unchanged from commit `a2c3865bb29b45a9718e280756e8212abd5cddc9` of its branch, which was only read. **Separate from DPO1.**

**The proof is correct. It discharges the representation-theoretic part of section 7 of the [multiplet note](../MULTIPLET_LABELS_2026_12_28.md) for every even `ℓ ≥ 2`. The spectral part stays open for `ℓ ≥ 4`, and so does the label 0.** Status **A**: no Lean, read by one person besides its author.

## Checked

| Step | Result |
|---|---|
| Model of `(ℓ,1,0,0)`: symmetric in `ℓ` slots, one more slot, total symmetrization zero, traceless | right for SO(9), and irreducible: its diagram has columns of length 2 and 1, together at most 9 |
| Invariants of a subrepresentation are restrictions of invariants of all tensors | used without being said; true, by complete reducibility. Now said. |
| 128: the element `−1` | right |
| 44: an odd number of slots, and at most four can enter a volume tensor | right |
| 84: pairings only, one slot of `Λ³` to each block and one to the last slot, so `k = ℓ` | right. The remark about volume tensors is not needed: with an even number of slots two volume tensors reduce to pairings. |
| The witness: symmetric, total symmetrization zero, traceless, value `(1 + 1/ℓ) A(x,z,w)(x·z)^{ℓ−1}` | right by hand; exact for `ℓ = 2…5` |
| Consequence for the spectrum | right, with the inputs named there |
| Reference: Lehrer and Zhang, arXiv:1612.03998 | exists; the abstract states the theorem used. I did not read the paper. |

**Independent test** ([`isolation_all_degrees.py`](../checks/isolation_all_degrees.py)), by weights and without invariant theory: 1,020 pairs of even degrees, `ℓ ≤ 60`, `k ≤ 66`, separately for 44, 84 and 128. No exception. Control: for odd `k = ℓ ± 1` the type does occur, through 44, so the restriction to even labels matters. Those labels lie in `K⁺`.

## Remarks

- The proof uses only that `k` and `ℓ` have the same parity, not that they are even.
- With section 5 of the note it gives one new fact: the type `(2,1,0,0)` has spectrum `[0, ∞)`. So the first open case is `ℓ = 4`.

## What remains

1. For even `ℓ ≥ 4`: gauge-invariant functions of type `(ℓ,1,0,0)` with energies near every `E ≥ 0`, or a proof that there are none.
2. The label 0. No rotation type isolates it, since every type in `S ⊗ T₀` occurs in `S ⊗ T₂`.

The Weyl count for a fixed degree was [assessed on 2026-12-27](ASSESSMENT_ASSISTANT_ODD_COUNTING_2026_12_27.md): no error found, status **A**. The branch has no newer version of it.
