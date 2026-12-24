# CELL1 candidate contract (2026-12-23)

**Status: GREEN**, run 51461241168 on `3abe2bc35` ([record](CELL1_GREEN_2026_12_23.md)). One job; no artifacts consumed. Sentinel `BFSS_CELL1_STRICT_PASS`, four `MODULE … PASS` lines.

`A_a` is `individualPhysicalOperator pairedAlgebraData pairedGaugeData a`, the closed charge on the physical Hilbert space, and `H` is
`originalMinimalPhysicalNormalizedHamiltonian`. All sixteen `A_a` have the same domain.

| Module | Root | Statement |
|---|---|---|
| `ClosedMultiplet` | `closed_mixed_pairing` | `⟪A_a u, A_b v⟫ + ⟪A_b u, A_a v⟫ = 0`, `a ≠ b`, on the common closed domain |
| | `closed_anticommute` | `A_a A_b u = −A_b A_a u`, `a ≠ b`, whenever both sides are defined |
| | `output_mem_domain` | for `u ∈ Dom H`, `A_a u` is in every charge domain, so both sides are then defined |
| | `eigenspace_dvd` | for `c ≠ 0`, if `{u : H u = c u}` is finite dimensional, its dimension is divisible by 256 |
| `CliffordDimension` | `clifford_dvd` | `2k` anticommuting operators with the same nonzero scalar square force `2^k ∣ dim` |
| `LinearMomentCompactness` | `core_confining_totallyBounded` | smooth compactly supported `f_j` with bounded `‖∇f_j‖`, `‖f_j‖` and `∫ w²‖f_j‖²`, `w² → ∞`, are totally bounded in `L²` |
| | `closure_confining_totallyBounded` | the same for limits in the weighted closure |
| | `linear_moment_totallyBounded` | the case `∫ ‖x‖ ‖f_j‖²` |
| `MixedAnticommutators` | `mixed_anticommutator` | already Q (RWEX1, run 51435670941); recompiled byte-identically as an input |

**Reused:** CSQ-F2 (run 46094976004) with NAG1 to NAG3 and CSQ-F0/F1 below it; upstream `FormCompactness`. The new compactness lemmas
replace the quadratic moment required there.

**Limits.** No eigenvector is shown to exist, and an eigenvalue of infinite multiplicity is not excluded. Nothing about Spin(9), `S ⊗ R`,
continuous spectrum, bounded unitaries on a spectral subspace, or any sector bound. The compactness lemmas are about functions: no
form bound is supplied.

**Local evidence (L).** All three modes passed with the exact [qualifier](qualify_cell1.py), donors built from source, stock `leanchecker`
replay, standard axioms only: [receipt](cell1_local_receipt.json). Workflow:
[`bfss-cell1-closed-multiplet-strict.yml`](../../.github/workflows/bfss-cell1-closed-multiplet-strict.yml), dispatch-only, main-only.
