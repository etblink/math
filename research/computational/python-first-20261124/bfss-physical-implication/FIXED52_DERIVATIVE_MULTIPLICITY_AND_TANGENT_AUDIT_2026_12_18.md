# FIXED52 derivative multiplicities and tangent transport

December 18, 2026 Pacific. Analytical transport and independent exact aggregation of the pinned directional records. This continues the [global polynomial uniqueness audit](FIXED52_GLOBAL_POLYNOMIAL_UNIQUENESS_AND_SOURCE_BOUNDARY_2026_12_18.md) and independently checks the multiplicity rules in the [November 28 analytical audit](local-exact/FINAL_ANALYTICAL_AUDIT.md). The qualified core covariance and operator crosswalk used here are identified in those records and in the [independent weighted-operator control](FIXED52_HIGHER_CORE_AND_WEIGHTED_OPERATOR_SOURCE_CONTROL_2026_12_18.md).

## Transport of the directional contractions

Write `D = [diag(x0,x1,x2) | 0]` and `E_ai` for the coordinate matrix. For a unitary lift U of a stabilizer element (R, O), suppose `R E_ai Oᵀ = σ E_bj`, with σ = ±1. Differentiating section covariance gives `∂_bj P(D) = σ U ∂_ai P(D)`. The linear B2 insertion has the same transformation, using the diagonal subtraction `A_ee = 16 I` as in the global polynomial derivation. Thus the two signs cancel both in `Re⟨∂P_l,∂P_r⟩` and in `−Re⟨B2 P_l,∂P_r⟩/2`. This preserves the order of l,r in β. Multiplicity comes from counting coordinate matrices, including those with vanishing directional contractions.

Use signed simultaneous permutations of equal diagonal axes. Their determinants can be made positive by paired signs on a color and active spatial axis. An unused spatial sign repairs the determinant of a permutation of unused columns. The six spatial columns numbered 3 through 8 are interchangeable for each color row. At 111 this gives diagonal, active off-diagonal and transverse weights 3, 6 and 18. At a rank-deficient fixture the zero diagonal columns join the unused spatial columns, independently of permutations of zero color rows. At 001 this gives a further reduction to four representatives:

| Direction | 00 | 02 | 20 | 22 |
| --- | ---: | ---: | ---: | ---: |
| Multiplicity | 16 | 2 | 8 | 1 |

This additional compression also covers the four rank-two fixtures. Across all 15 fixtures it reduces the number of representatives for τ and β from 146 to 122. The corresponding fitting-only counts are 127 and 103. The reconstruction still uses the original 13 points.

## Tangent route and exceptional directions

Take p < q and the skew generator J with `J[p,q] = +1`. The color and spatial base velocities are `JD` and `−DJ`. In the ordered coordinates (p,q),(q,p), those velocities are `(xq,−xp)` and `(−xp,xq)`. For normalized Majoranas t with anticommutator 2δ, the color lift derivative is `Gc/2`, where `Gc = Σβ t_(β,p)t_(β,q)`. The spatial lift derivative is `Rs/8`, where `Rs = Σ_c Σ_βγ (γ_pγ_q)_(βγ) t_(β,c)t_(γ,c)`. The factors follow from `[t_i t_j,t_k] = 2(δ_jk t_i − δ_ik t_j)` and the spinor generator `γ_pγ_q/2` of J. This uses the forward color action and the transposed right spatial action.

For Δ = xq² − xp² nonzero, the literal derivatives obey

```text
∂_pq P = (4 xq Gc + xp Rs) P / (8 Δ)
∂_qp P = (4 xp Gc + xq Rs) P / (8 Δ).
```

For i ≥ 3 and nonzero xa the spatial velocity is `−xa E_ai`, hence `∂_ai P = −Rs P/(8 xa)` for the (a,i) plane. The invariant multipliers have zero derivative along these tangent directions. The archived implementation uses the literal ordered product rule for every diagonal direction, equal-square active pair and transverse direction whose row has xa = 0. The original records use i = 3 as the transverse representative. This is an analytical check of the formulas and the route conditions. It reuses the previously established core covariance.

## Exact replay

The [independent verifier](local-exact/fixed52_derivative_aggregation_control.py) reads the pinned ZIP and reconstruction inputs, verifies archive and member digests, constructs determinant-one coordinate transports, and sums the pinned directional values as rational numbers. It does not import or run the archived kernels or aggregation scripts. The complete [verifier output](fixed52_derivative_aggregation_receipt_2026_12_18.json) retains the explicit maps for every coordinate.

| Check | Exact agreements |
| --- | ---: |
| Aggregate τ, all 15 points | 2,040 |
| Aggregate β, all 15 points | 3,840 |
| Redundant archived directions for τ and β | 5,488 |
| Further equalities from zero-column transport | 9,408 |
| Canonical diagonal ν and t readback | 23,040 |

The verifier checked 93 archived tangent routes and 67 literal routes. Changing the sign of the spatial term breaks the target velocity in 83 tangent routes. Keeping only one transverse column changes 1,080 τ and 1,920 β entries. Canonical ν stores the derivative pairing before multiplication by xa; canonical t includes xa/2. The ν and t comparisons are readback of the archived diagonal convention.

## First complete literal fixture

At 001, regenerated all 16 homogeneous sections from all 52 rows using the independent NumPy occupation implementation, the pinned seed and explicit ordered differentiation at 00, 02, 20 and 22. The source variant applies the [recorded patch](local-exact/fixed52_all_rows_direction_trial.patch) to the [previously verified implementation](local-exact/fixed52_full_rank_core_control.py) at commit `16c5a5020bc51bf9c971bbb9414b38be414444ce`, blob `0562b1054af51edfbe6aa93062c1ebbb086450ee`. The variant enables all 52 rows, reads raw directional targets, and permits empty section vectors. The guarded primitive arithmetic and arbitrary-precision group sums are unchanged. The 02 and 20 comparisons directly differentiate coordinates whose archived values were obtained by tangent transport.

The four directions gave 4,736 exact raw comparisons, including repeated static values. The [rank-one readback](local-exact/fixed52_rank_one_source_readback.py) then combined the regenerated τ and β with the four weights above and reproduced 2,336 distinct canonical values across all seven families, including 464 nonzero values. The two zero singular values set their ν and t diagonal components to zero. Covariance sets off-diagonal color components to zero. The [rank-one receipt](fixed52_rank_one_literal_source_receipt_2026_12_18.json) records the output hashes and counts.

Reproduction from the exact extracted archive and a copy of the pinned source:

```sh
patch -o /tmp/fixed52_all_rows_direction_trial.py \
  fixed52_full_rank_core_control.py fixed52_all_rows_direction_trial.patch
mkdir -p rank_one_directions
for coord in 00 02 20 22; do
  python /tmp/fixed52_all_rows_direction_trial.py EXTRACTED_ROOT 001 "$coord" \
    > "rank_one_directions/direct_001_$coord.json"
done
python fixed52_rank_one_source_readback.py ARCHIVE.zip rank_one_directions
```

The multiplicity and tangent-route obligations are discharged within this analytical and exact computational scope. The full literal source check covers one of the 13 fitting fixtures. The other 12 fittings, the complete literal weighted moment correspondence, and the native existence theorem remain open.

The exploratory all-row 111 direction 01 and 123 direction 03 processes were terminated by the host with exit 137 before producing comparison output. The 123 directions 01 and 10 reached core construction and were stopped during grouped contractions without a complete comparison. All four exploratory directions contribute no evidence. The rank-one results completed with the existing exact arithmetic guard.
