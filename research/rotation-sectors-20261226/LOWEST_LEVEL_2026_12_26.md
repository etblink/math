# Odd `ℓ`, first step: the lowest fermion level

Mathematics Project Lead, 2026-12-26. **L**: strict local compile and `leanchecker` replay, axioms exactly `propext`, `Classical.choice`, `Quot.sound`. **Not qualified, not reviewed.** This is a statement about fermions at one frozen point. **It is not yet a statement about the Hamiltonian or its spectrum.** Obligations D2 and D4 of the [plan](PROOF_OBLIGATION_ODD.md). [Receipt](lean/LOCAL_RECEIPT_2026_12_26.json).

## Statement

48 anticommuting operators with square one, in three colours `a`, `b`, `c`, sixteen each, on any complex vector space. Colour `c` is frozen along axis 8. The gamma matrices are the original ones of the repository. Let `y` be

- in the lowest level of the heavy fermions: `b_α y = z (γ_8)_{αα} a_α y`, `z² = −1` (both signs of the coupling), and
- killed by the full rotation generators of the five planes (0,1), (5,6), (2,4), (1,3), (4,6).

| | Declaration |
|---|---|
| The rotation by `π` in the plane (8,7), followed by the colour half-turn `b ↦ −b`, `c ↦ −c`, leaves `y` unchanged | `LowestLevel.half_turn` |
| So if this combined half-turn is `−1` on `y`, then `y = 0` | `LowestLevel.odd_vanishes` |
| The generator of the plane (8,7) on the light fermions has only the weights `−2, 0, 2` on `y` | `LightInvariants.light` |
| The colour half-turn is the product `∏ b_α c_α`, equal to a product over pairs | `LowestLevel.half_eq` |

`odd_vanishes` is step 4 of the plan on the fermion side: `v` of odd `ℓ` has no component in the lowest level.

## Proof

**No 256-component matrices.** The plan rated D2 as the highest risk for that reason. What replaces them:

1. *Four operators.* If four commuting operators with square `−1` have sum zero on `y`, their product is one on `y`. Three lines of algebra (`CliffordWords.four`).
2. *Pairs.* `γ_0 γ_1` and `γ_5 γ_6` connect the same pairs of indices, with equal signs on half of them and opposite signs on the other half. So two generators give two sums of four, and by 1 two products of eight operators that are one on `y`. The same for (2,4), (5,6) and (1,3), (4,6).
3. *A code.* With `K_u = m_u m_{u+8}`, `u = 0..7`, these products are products of four `K_u`. The occupied modes then form a word of the **extended Hamming code** of length 8, whose words have weight 0, 4 or 8. That is the statement on weights. The kernel checks 256 sign patterns.
4. *Heavy fermions.* On the lowest level the generators of `a` and `b` cancel, and `K_u` of `a` and `b` agree. The rotation and the half-turn then give `(1+K)²K = −2` for each of eight pairs, and `(−2)⁸ = √2¹⁶`.

**Controls.** With one code condition removed, or with weights `±1` instead, the kernel refutes the statement on codes. With the sign reversed `half_turn` no longer compiles. The separate [exact computation](checks/odd_sign.py) (C) finds three such light states, so the hypotheses can be met.

## What is missing from here to the spectrum

- `rot` is `∏(1 + K_u)`, which is the rotation by `π` up to the factor `√2⁸`. That it is the original group element on fermions is not proved here (D3).
- One frozen direction, axis 8, and the explicit matrices. Other directions: new obligation D7.
- Everything about functions: D1, D3, D5, D6.
