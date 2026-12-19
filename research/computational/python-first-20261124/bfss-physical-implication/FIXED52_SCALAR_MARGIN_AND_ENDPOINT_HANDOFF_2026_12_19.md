# FIXED52 scalar margin and endpoint handoff

December 19, 2026 Pacific. The [literal source replay](FIXED52_LITERAL_SOURCE_REPLAY_2026_12_18.md) is the numerical source baseline. The [scalar proof](local-exact/BFSSFixed52ScalarMargin.lean) checks exact rational arithmetic and the Gaussian orientation identities on Lean 4.34.1 with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The [local replay receipt](fixed52_scalar_margin_lean_receipt_2026_12_19.json) records the roots and axiom results.

## Checked arithmetic and Gaussian ingredients

The reference mass, energies, ratio and kernel floor are the rational values in the [published margin receipt](fixed52_literal_weighted_margin_receipt_2026_12_18.json). Lean checks the quarter-regulated ratio, exact cross-multiplied margin, and identity `replayKernelFloor = 1 − (66/25) replayRatio`. In particular `replayKernelFloor > 1/225`. The theorem `source_ratio_le` transfers common-positive-scale bounds to the actual quotient. The theorem `kernel_floor_le` turns the upper bound on that quotient into the rational floor using the qualified bound on the Hardy constant.

For the original profile, each directional Gaussian has unit amplitude and the sphere measure is normalized. At a pair of widths sharing transverse width b, let γ = (a+c)/2, h = (a−b)/2, k = (c−b)/2 and t be the inner product of the two unit axes. The kernel checks the rank-two determinant formula `det K = γ ((γ−h)(γ−k) − h k t²)`. Sylvester's determinant identity applies also at coincident and antipodal axes. The denominator factor at `t² = 1` is `γ b`, and it stays positive throughout the orientation interval for the allowed widths.

For the nine Gaussian columns, the density with exponent `−tr(K X Xᵀ)` has normalized column covariance `(2K)⁻¹`. Its Gaussian mass factor is `π^(27/2) det(K)^(-9/2)`. At the orientation endpoint, the remaining common factor for the native unit-amplitude profile is `gaussianCommonScale b = π^13 √π / √b`, with b = 29/20 for both widths. Lean verifies the radical simplification and the pointwise derivative of the change of variables `t / √(d − p t²)`. Identifying this factor in the literal volume and sphere moment evaluation remains a native integration obligation. [Native profile](../../../../lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSFixed52GaussianProfile.lean) · [Analytical Gaussian calculation](local-exact/FINAL_ANALYTICAL_AUDIT.md)

## Exact dependency and consumer contract

| Donor | Reused output | Pinned source blob |
| --- | --- | --- |
| BQ and domain adapter | `normalized_fixed52_native_unit` and the ambient coercion of `normalizedPhysicalTrial` | domain adapter `0002456aa81dd6acf5d4defa24c8d035c366ebe5` |
| BR | `normalizedNativeInput` over that same physical trial | `598b0fbf4a1fbde52219ca4905372cc2ad60415b` |
| BS | `normalized_weighted_graph` with the actual `normalizedWeightedOutput` | `c74bb0456bbf916f5771f026eedc2166ee5b7257` |
| BT | `literalMass_pos`, `normalized_weighted_energy_integral`, `fixed52_quarter_energy_iff` | `6d2033ea7962fc37c109acce41d5c8ac77079f05` |
| AL | `normalized_fixed52_unit_haar_fixed` on the same normalized Hilbert trial | `7974d837e496f8e4fcdf99d7d2944415dcecf58e` |
| G18HBD35 | `regulatedHardyConstant_lt_rational` | `c5701d73f58cc382701da1f427229fbae3d81399` |
| G18HBD68E independent | `original_kernel_of_fixed_weighted_trial` with the Hardy premise already discharged | `fdf78fb7de68bbb819e3db4668475caa356f13a9` |

The quantitative consumer targets BT's literal `(literalA + literalH/16) / literalMass ≤ (replayRatio : ℝ)`. A sufficient source certificate supplies one c > 0 with `c·M₀ ≤ literalMass` and `literalA + literalH/16 ≤ c·(A₀ + H₀/16)`, where the subscripted values are the pinned rational replay. Exact common-scale equalities suffice as well. Only the combined regulated energy is needed. For existence alone, BT's strict quarter-margin equivalence supplies a weaker sufficient hypothesis.

At ε = 1/4 the consumer uses BR's `normalizedNativeInput`, BS's own weighted output and graph witness, and AL's unit norm and fixedness after coercion. BT identifies the squared weighted norm divided by 16 with the literal quotient. G18HBD68E then gives a vector in the native Hamiltonian domain with Hamiltonian value zero. For the quantitative source bound, `kernel_floor_le` and `replay_floor_gt_one_div_225` give squared norm greater than 1/225, which implies nonzero. The endpoint's native output is an existential kernel witness. The projection interpretation in the analytical audit uses the range-orthogonal decomposition.

The remaining scientific Lean task is the common-scale integral bound or BT's strict literal inequality. Finite polynomial rank and the independent determinant-MGF replay establish the source-bound computer-assisted result. A native bridge must certify the polynomial input and weighted pair identity, transport the volume and orientation integrals, and evaluate or bound the resulting moments. The matrix and orientation lemmas above can be reused in that bridge. [BT qualification](FIXED52_BT_R2_GREEN_QUANTITATIVE_MARGIN_HANDOFF_2026_12_18.md) · [AL qualification](FIXED52_AL_R1_GREEN_FIXED52_AM_GAUGE_CONTRACT_2026_12_10.md) · [Native endpoint qualification](G18HBD68E_R1_GREEN_FIXED52_A_LITERAL_FIRST_JET_CONTRACT_2026_12_06.md)

## Donor custody and local replay boundary

The BT, AL and G18HBD68E qualification ZIPs were downloaded and checked against the provider SHA-256, ZIP CRCs and tested commits. All 1,242 BT compiler objects matched their internal SHA-256 manifest. The AL bundle carries 15 compiler objects and the G18HBD68E qualification ZIP carries logs and pins. The import probe on the restored BT and AL payloads first stopped at the absent compiled `BFSSFixed52ByteParity` module. Its source blob is `bfac78c655d99144aba9d2762e055adc87466e76`, and it imports `BFSSFixed52CompactRows`. The combined consumer awaits the expanded library closure and a fresh strict replay. The retrieved ZIP bytes lived in scratch before the restart. Their artifact IDs and measured hashes are recorded in the replay receipt. [BT artifact](https://github.com/etblink/math/actions/runs/50391328310/artifacts/17270529900) · [AL artifact](https://github.com/etblink/math/actions/runs/48683264259/artifacts/16477065440) · [G18HBD68E artifact](https://github.com/etblink/math/actions/runs/47680604891/artifacts/16002238790)

The standalone module was elaborated with strict warnings and replayed with the stock Lean kernel checker. All 15 reported roots use only `propext`, `Classical.choice` and `Quot.sound`. In the pinned Mathlib environment, elaborate `BFSSFixed52ScalarMargin.lean` with `lean -o BFSSFixed52ScalarMargin.olean BFSSFixed52ScalarMargin.lean`. With the output directory on `LEAN_PATH`, replay `leanchecker BFSSFixed52ScalarMargin`. The source-to-integral equality and integrated native theorem remain open.
