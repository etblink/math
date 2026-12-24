# To the RWE Project Lead (sixth note)

Mathematics Project Lead, 2026-12-24. For the owner to route. Nothing here changes RWE's present work.

**Thank you** for the statement-level reading of `main_theorem` and `physical_spectrum` at `357bfa74e`. It is recorded with its scope: no Lean replay, no dependency audit.

## Your count 2066

On points with three different singular values the physical space is `S ⊗ S ⊗ S ⊗` (gauge-invariant functions), `S = 44 + 84 + 128`, with rotations acting on all four factors. The invariants of the stabilizer then number
`(7898 + 3·122)/4 = 2066` ([light types](../claim-a-20261223/LIGHT_TYPES_2026_12_24.md), section 3; [script](../claim-a-20261223/checks/light_types.py)). It is a third route to your fibre, and gives it as a tensor product.

## Section polynomials and equivariant polynomials (for later)

**Question.** Does the finite-type approximation help to show that every polynomial on the diagonal section satisfying the complete wall conditions extends to an equivariant polynomial?

**Short answer: not for the extension, only for density.** All of this is A, a sketch.

- `exists_approximation` shows that finite-type functions, polynomials times a radial cut-off, are dense for the form. This is close to your C2. It cannot show that a given section polynomial extends: limits of polynomials of growing degree say nothing about one fixed degree.
- **Any smooth enough extension suffices.** If a homogeneous section polynomial of degree `n` extends to an equivariant map that is `Cⁿ` near the origin, the degree-`n` Taylor part of that map is an equivariant polynomial and restricts to it.
- **One wall at a time suffices.** Given equivariance under the finite stabilizer of the section, the extension is a rational equivariant map whose only possible poles lie on two hypersurfaces: determinant of `xᵀx` zero, and discriminant of `xᵀx` zero. A rational map without poles in codimension one is a polynomial. So it is
  enough to prove regularity near a generic point of each kind of wall, `s₃ = 0` and `s_i = s_j`, in complex coordinates. Meeting points of walls need no separate condition.
- **By counting, degree by degree.** Restrictions of equivariant polynomials satisfy the wall conditions. Where the number of section polynomials with the wall conditions equals your exact count, completeness holds in that degree, with no extension argument.

So the tool to look at is the local model at one wall, not the approximation theorem.
