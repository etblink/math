# Assessment: the assistant's odd-sector counting

Mathematics Project Lead, 2026-12-27. Read: branch `research/triangular-structure-20261227`, commit `348c789e7d1edaf61084c8a9bd87bc2827e1a9a3`, folder `odd-counting`: `HANDOFF_2026_12_27`, `COMMON_ODD_SPACE`, `ANGULAR_GROWTH`, `FIXED_DEGREE_COUNTING`, `README`. The branch was not changed or merged. The other files of that branch (triangle atlas) were not read.

**All three arguments are sound as far as I can see. The first two are now proved in Lean. The third stays an analytical draft.**

| Note | Finding | Status |
|---|---|---|
| `COMMON_ODD_SPACE` | Correct. Lean gives a bit more, because the odd functions fit into the machinery of CLA7. | **L**, `ExtendedPart.odd_uniform` |
| `ANGULAR_GROWTH` | Correct. The potential term is not needed; `LowEnergy.kin_le` and `OddSpace.space_bound` suffice. Stated without fractional powers. | **L**, `AngularGrowth.growth` |
| `FIXED_DEGREE_COUNTING` | I went through each step and found no error. See below. | **A**, unqualified |

## The Weyl law `N_n(E) ~ r_n · 0.01236… · E^(9/4)`

Checked by hand:

- Stabilizer of a regular orbit, and `𝒜_n` finite-dimensional and independent of the point of the chamber.
- The density `w` with its 24 affine factors; the chamber is convex.
- The weighted Poincaré inequality, with its constant `3 · 2^26`.
- The count of low cells: `O(E^(9/4))`, and `O(E^(9/4)/L)` for the far valley. This is where a naive count would fail.
- The localization error `O(E^(-1/2))`; the order of limits; the lower bound with compactly supported trial functions.
- The integral `Γ(1/4)³ Γ(5/2) / (96 Γ(13/4)) ≈ 0.25888`.

**The open number is computed.** By Frobenius reciprocity `r_n = dim(W_n) · m_n`, where `m_n` is the multiplicity of `W_n` in the fermion space under the lifted stabilizer. [Exact characters](../checks/representation_checks.py) give:

| `n` | `dim W_n` | `m_n` | `r_n` |
|---|---|---|---|
| 1 | 9 | 9,834 | 88,506 |
| 3 | 156 | 53,806 | 8,393,736 |
| 5 | 1,122 | 138,465 | 155,357,730 |

If the draft is right, `N_1(E) ~ 1094.4 · E^(9/4)`, counted with full multiplicity. Weak point of my computation: the sign of the gauge part on two colours. It enters squared, so it drops out. The control with trivial fermions gives the known values 1, 0, 3.

## Not adopted

- Formalizing the Weyl law. It is a large project, and it does not bear on zero energy or on the even multiplets.
- Any use of the counting law as a test of chaos; the note itself warns against it.
- Merging the branch. Its triangle material is outside this proof track.
