<!-- Reading required by F4 of SEC1, passed on by the owner on 2026-12-27. Findings condensed by the Project Lead; files, commit, verdict and limits as stated by the author. -->

# Mathematics Assistant: reading of S6a to S7d (condensed)

**Question asked.** Do S6a to S7d with `spectrum_iff`, `part_iff`, `isEigen_iff` together state: "On `K_l` the spectrum of `H0` is, as a set, `[0, infinity)` for even `l`, and purely discrete and positive for odd `l`"?

**Answer: yes.** Verdict: PASS, statement correspondence.

- "On `K_l`": S6a, S7a, `part_iff`. The fixed subspaces of both projections are exactly `K_l`; idempotence makes them the ranges.
- "the spectrum of `H0`": both operators are restrictions of the same `H0` with the restricted domain; the spectrum is defined by the absence of a bounded two-sided inverse.
- "as a set `[0, infinity)`", "even": S6c, an equality of sets, for every natural `m`, `l = 2m`, zero included.
- "purely discrete": S7c and S7d together: exactly the eigenvalues, finitely many below each bound, finite multiplicities, dense span of eigenvectors.
- "positive": S7c, a strictly positive lower bound.
- "odd": S7a to S7d, for every odd natural number.
- S6b and S7b add self-adjointness.
- Nothing substantive stands only in a comment.

**Outside the reading:** the identification of `K_l` with the usual rotation sector (S1 to S3).

**Read** at commit `d0326a2a3dd5189d0003c7f34f2c1b81abb5e6eb`: `SectorStatements`, `Sector`, `RotationSector`, `OddTarget`, `TopSpan`, `OddLevel`, and further files for definitions. Lean was not run; the proofs were not verified.
