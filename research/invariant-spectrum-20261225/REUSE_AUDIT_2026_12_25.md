# Reuse audit for S1 to S11

Mathematics Project Lead, 2026-12-25. Bounded audit requested by the owner. Statements were read in the source, not inferred from names. All files are as of commit `2d2f646f6fd9730f50598cb1566c09d945dacf79`. Run and receipt come from the network search; every run listed has an accepted record. `K/` = `lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/`, `U/` = `lean/OAI/MathematicalPhysics/BFSS/` (upstream), `X/` = `research/computational/python-first-20261124/bfss-physical-implication/local-exact/`, `CA/` = `research/claim-a-20261223/lean/`.

**Result.** S1, S3 and the covariance in S4 needed far less new work than planned. The Fixed52 track had already built the operator `Y`, its powers on the invariant vector, and their covariance. What is really new is the analysis: S6, S7, S8, and the assembly S10, S11.

## Dependency map

### Directly reusable (used now, statement unchanged)

| For | Declaration | Where | Run |
|---|---|---|---|
| S1 | `FCP.BFSSSU2GaugeG4K9D.sourceUnconditionalCoreCharge_equal`: the original charge is the deformed charge at `(1, 0)`, any `N` | `K/OperatorDependencies/SU2BFSSG4K9D…` | 42325087575 |
| S1 | `MixedEnergy.remainderCore_apply`, `BFSSKinetic.kineticDerivative_twice`, `AlgebraData.deformedRealField_anticommutator`, `cliffordLinear_sq`, `deformedPotentialCoefficients_total` | `U/MixedEnergy`, `U/Kinetic`, `U/DeformedCharge`, `U/CliffordSymbols`, `U/PotentialBasis` | upstream, built from source in each gate; no receipt of their own |
| S1 | `FCP.SingletWitness.square_eq`: on the invariant core all charges have the same square | `CA/SingletWitness` | 51672156549 (CLA5), from 45463186211 (`physicalSquareDifference`) |
| S1 | `FCP.BFSSMasslessM1b…_eq_quantized`, `M1c…_eq_sourceDifference`: `Y` as a quadratic form in `θ` | `K/BFSSMasslessM1b…`, `M1c…` | 45056662238 |
| S3 | `FCP.BFSSFixed52.packedAxisEight_original`, `coreY_anchorRay`: `Y` at the axis in packed coordinates | `K/BFSSFixed52YukawaAnchor` | 47691947434 |
| S3 | `packedEvenIntertwine`, `packedOddIntertwine`, `reindex_weighted`, `evenWeight_agrees`, `oddWeight_agrees` | `K/BFSSMSYPackedCarrier`, `BFSSMSYPackedBilinear` | same chain |
| S4 | `FCP.BFSSFixed52ActualCoreBinding.originalSeedCore_actualGauge_forward`: `g (Y(x)^p s) = Y(gx)^p s` for the whole gauge group | `X/BFSSFixed52ActualCoreBinding` | 49991489386 |
| S4 | `FCP.BFSSFixed52Independent.original_fixed52_all_families_plane_of_seed_fixed`: same for rotations in the planes `(i, 8)`, if `s` is fixed | `X/BFSSFixed52HaarBridge` | 48683264259 |
| S4 | `original_fixed52_planeUnitary_fixed`: `s` is fixed, every angle; `originalSeed_actualGauge_fixed` | `X/BFSSFixed52ExponentialAudit`, `X/BFSSFixed52SeedKBinding` | 48674951212, 49907672429 |

### Reusable with an extra lemma

| For | Donor | What is missing | State |
|---|---|---|---|
| S3, S4 | Fixed52 `coreY` | that the original `deformedFermionField 1 0 x` **is** `coreY` | **proved here**, `FieldPowers.field_eq` (L) |
| S3 | `tree_value` (L) | that the integer sum is a left eigenfunctional of `Y` | **proved here**, `TreeFunctional`, `Channel` (L) |
| S2 | `Levels.levels` (L) | the 16 commuting terms of `Y` at `e₈ ⊗ e₀` | open, short |
| S4 | the two covariances above | rotations and gauge transformations carry every `n ⊗ q` to `e₈ ⊗ e₀` | open. Donors: `FCP.BFSSFixed52ActualCoreBinding.actualColor…`, frames in `CA/Frame…` |
| S10 | `original_fixed52_hilbert_rotation_of_core_covariance` and `normalized_fixed52_haar_of_core_covariance` in `lean/diagnostics/BFSSFixed52SpatialScalarsAudit` (48683264259) | proved for the Gaussian trial only. Same steps for `f`: pointwise covariance ⇒ fixed by the generators ⇒ by the closed subgroup ⇒ by the average | open |
| S10 | `FCP.Approximation.mem_invariantCore`, `FCP.SingletShells` (CLA5) | gauge equivariance of `f` from `Z_gauge` | open, short |
| S6 | `twice_invariantU_eq_rowTrace` (`K/BFSSFixed52GaugeScalars`), `FCP.ColourNet.V_rows` | gradient and Laplacian of `V`; `det M` bound | open |
| S11 | `FCP.SpectrumIff` (CLA6), `FCP.Reduction` (CLA7) | restriction to the rotation-invariant subspace | open |

### Related, not transferable

| Result | Reason |
|---|---|
| `AlgebraData.massless_coreForm_energy` (42325087575) | a quadratic form for one function. The pointwise identity follows more directly from the same ingredients, without polarising and without a density argument. Correct, now unnecessary |
| `normal_fermion_ground_*`, `NormalCocycle`, `normalFermionFrequency` (upstream) | need the massive potential `h = m = 1` or its zero set |
| G18HBD50, 51, 52 (47161183002, 47173804613, 47193860181) | averages of spinor columns over rotations. Averaging our trial functions loses the norm (see [failed approaches](FAILED_APPROACHES.md), 1) |
| G18HBD59, 67A, 67B | moments in the ninth axis and the highest spinor. They concern spin-½ columns, not invariant states |
| G18HBD66A `pairedColorQuadratic_conjugation` (47584779587) | quadratics **diagonal** in colour. `Y` contracts colour with `ε` |
| signed exchange: `packedPlane02_zero_of_signed_exchange`, `frozen_signed_exchange` (49348178703, 49663197362) | show that `s` is colour invariant. Already contained in `originalSeed_actualGauge_fixed`; says nothing about the levels of `Y` |
| `S1V52K1D18D…SpinUnitFactorization` | Clifford generators as products of spin units; no statement about `Y` or `s` |
| Fixed52 Gaussian trial, `PhysicalMembership`, `PolynomialDerivative`, `HilbertMass` | bound states with Gaussian decay; derivative bounds are not explicit (compactness) and only first order. Our functions extend along the valley |
| `deformedFermionField_growth` (upstream) | constant in `‖Y(x)‖ ≤ C‖x‖` is not explicit |

### Derivations that are now unnecessary

- G18HBD64, 65, 66B, 66C (infinitesimal covariance): the group version for all angles is available.
- The average over charges through `literalSingleSpinor` and `normalOrder_apply`: replaced by the direct proof. Kept as an independent comparison.
- The exact norm `4/1287`: only `p(Y)s ≠ 0` is needed.
- `quantizeFrequency_diagonal` for S2: possible, but the 16 commuting terms are already explicit.

### Remaining open obligations

At the time of the audit: S2 applied to `Y`; S4 transitivity; S6; S7; S8; S10; S11. For the current state see the [obligations](PROOF_OBLIGATION.md).

## S1 checked twice

**Lean** (`PointwiseHamiltonian.averaged_square`, any `N`, any core function; `CoreHamiltonian.square_apply`, each single charge on the invariant core):

    Q_α² f = −½ Σ_p ∂_p² f + V f + Y f,   Y(x) = (i/2) Σ_{r,s} K_rs θ_r θ_s,   K_rs = −Σ_{j,C} f_{s₂ r₂ C} x_jC γ^j_{r₁ s₁}.

**Independent** ([script](experiments/hamiltonian_identity.py), C, integer arithmetic): each charge is expanded from the definition of `charge` as a polynomial differential operator over the Clifford algebra and squared. It does not use the averaging argument.

| Check | Result |
|---|---|
| kinetic part squared is `−½ Δ`, for each charge | exact |
| potential part squared is `V`, for each charge | exact |
| the average of the mixed terms is `Y` with the coefficients above, sign included | exact |
| single charge minus average | `Σ_{i,C} γ^i_αα x_iC 𝒢_C`, `𝒢` the gauge generators; zero on the invariant core |

With structure constants `√2 ε` this is `Y = (i/√2) Σ ε_{ACD} x_jD γ^j_αβ θ_αA θ_βC`: the formula in [PROOF](PROOF.md), derived by hand before, is confirmed. No sign or factor changed.

## S3, what is proved

`ell` is the linear functional on the fermion space given by the 256-term sum. For the original field `Y` at `e₈ ⊗ e₀`:

    ell (Y v) = −8√2 · ell v   for every v,        ell s = 896/√8072064.

So `ell (q(Y) s) = q(−8√2) · ell s` for every polynomial `q`, and `p(Y) s ≠ 0`. This statement contains `Y`, `s` and no phase convention. **It does not say that the channel is unique.**
