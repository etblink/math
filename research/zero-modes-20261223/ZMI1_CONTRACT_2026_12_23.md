# ZMI1 candidate contract (2026-12-23)

**Status: dispatched by the owner**, run [51480186595](https://github.com/etblink/math/actions/runs/51480186595) on `0fd0ac1f4872d6f7cb62af3ef3272609cf804a09`; result not yet assessed. Prepared after ZMR1 was GREEN and assessed ([record](ZMR1_GREEN_2026_12_23.md)). One job; no artifacts
consumed. Sentinel `BFSS_ZMI1_STRICT_PASS`, nine `MODULE … PASS` lines. The four ZMR1 modules are rebuilt from the same blobs.

**Main statement** (`zero_mode_rotation_invariant`). For the original physical SU(2) Hamiltonian `H`:

    u ∈ dom H,  H u = 0   ⟹   pairedRotationHaarProjection u = u.

The group is the compact group of paired rotations of G18HBD31, acting on the full Hilbert space as in G18HBD32. No other hypothesis.

| Module | Root | Statement | Scope |
|---|---|---|---|
| `MultiplierSize` | `rotationMultiplier_bound` | `Σ_α ‖Λ_α f(x)‖² ≤ (‖x‖²/32) ‖f(x)‖²` | every N |
| | `rotation_symmetric`, `rotationMultiplier_symmetric` | `J_ij`, `Λ_α` are symmetric on the core | every N |
| `CoreEstimate` | `cutoff_estimate` | `‖χ J_ij f‖ ≤ ‖G‖ + √2 ρ q(f)^{1/2}` for `χ` smooth, radial, `\|χ\| ≤ 1`, zero beyond `ρ`, and any core `G` with `\|x\|\|∇χ\|\|f\| ≤ \|G\|` | every N |
| `WeakRotation` | `weak_rotation_zero` | `f_n → ψ` in `L²`, `q(f_n) → 0` imply `⟨J_ij φ, ψ⟩ = 0` for all test functions `φ` | every N |
| | `closedGraph_weak_rotation_zero` | the same for `(ψ, 0)` in the closed graph of the sixteen charges | every N |
| `PairingDerivative` | `pairing_constant` | `t ↦ ⟨a_t, ψ⟩` is constant if its pointwise derivatives are uniformly bounded, uniformly supported and pair to zero with `ψ` | every N |
| `ZeroModeInvariance` | `generator_eq` | the generator of the paired rotation in plane `(i, 8)` is `i J_{i8}` | SU(2) |
| | `group_fixed` | weak vanishing of the eight `J_{i8}` implies invariance under the group | SU(2) |
| | `zero_mode_graph` | `H u = 0` puts `(u, 0)` in the closed charge graph | SU(2) |

With `ρ = 2R` the constant `√2 ρ` is `2√2 R`, the constant of the RWE review. The all-plane constants, the low-energy statement and the sector
bound of [the audit](ZERO_MODE_AUDIT_AND_ESTIMATE_2026_12_23.md), now under review by RWE, are **not** used and not in scope.

**Reused, not re-proved:** the paired rotation action, Haar projection and fixed space (HBD20, 30 to 33); derivatives at angle zero (HBD62 to 64);
the bilinear form of the generator (HBD24, 66B, 67B); Hamiltonian, weak form and domain (L6H5E8, CSQ-F2); `charge_realCutoff`, symbol norm.

**Limits.** GREEN would not show that a nonzero zero mode exists, that it is unique, that zero is isolated, that any sector has a gap, or any
physical claim. The statement holds vacuously if the kernel is `{0}`. For N > 2 only weak vanishing of the generators is proved, not
invariance under a group.

**Prior art.** The theorem is known: Sethi and Stern, hep-th/0001189; Hasler and Hoppe, hep-th/0211226; our September 24 preprint. New here is the
machine-checked proof for the original operator, through RWE's test-function estimate (`12fac40f`).

**Cost.** 446 OAI modules are built from source (CELL1 built 327 of them). Workflow:
[`bfss-zmi1-zero-mode-invariance-strict.yml`](../../.github/workflows/bfss-zmi1-zero-mode-invariance-strict.yml), dispatch-only, main-only.
**Local evidence (L):** [receipt](zmi1_local_receipt.json), exact [qualifier](qualify_zmi1.py), all modes.
