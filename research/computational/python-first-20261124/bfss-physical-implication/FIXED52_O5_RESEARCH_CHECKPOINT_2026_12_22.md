# FIXED52 O5 research checkpoint (2026-12-22)

This checkpoint consolidates the O5 investigations of December 19–22, as the owner requested on 2026-12-21 at 23:05 (item D). Evidence labels: **Q** CI-qualified, **L** local strict Lean replay, **A** analytical, **C** computation (exact unless marked float), **H** hypothesis. Mathematical qualification implies nothing physical.

**Scope of every negative result below.** These results concern the *tested methods* and the *current trial space*: the frozen 52-row trial, its 16 homogeneous sections and the singlet or native representations used. They do **not** show that an efficient O5 proof is impossible.

## Where the question stands

| Layer | Status |
| --- | --- |
| Existence of a nonzero zero-energy vector, given the seven O5 identities | **Q** (BW, run 50716249847) |
| Existence, given `66·literalA < 25·literalMass` (no `literalH`) | **Q** (BX, run 50978201610). The antecedent is **not** qualified |
| The O5 identities / the margin itself | **A+C** exact (frozen reconstruction, multi-prime CRT); native **open** |
| Seed existence (nonzero, invariant under Lean's rotation and colour actions) | **Q** (AJ, AK, BE R3) |
| Seed uniqueness (the invariant space is the line through the seed) | **C** exact; native F_p layer: see [native seed record](FIXED52_NATIVE_SEED_CHARACTERIZATION_2026_12_22.md) |

## Investigations

### 1. Exact native evaluation of O5

Records: [feasibility](FIXED52_NATIVE_O5_LEAN_FEASIBILITY_2026_12_21.md), [S3|S3 pilot](FIXED52_S3S3_KERNEL_PILOT_2026_12_21.md), [B1](local-exact/BFSSFixed52AdaptedModeBinding.lean).

- **Established.**
  - B1 (L): adapted-mode CAR and commutators in Lean.
  - S3|S3 at fixture (1,2,3): one exact mass Gram entry, native in the kernel (L, about 1,500 s, five sectors).
  - Kernel design lessons: literal trees, bounded recursion depth, one declaration per row group.
- **Ruled out (tested scope).** The pilot design does not scale: about 9 h per fixture for mass, an estimated 10²–10³ kernel-hours for all families (H, extrapolated).
- **Open.** Any design an order of magnitude cheaper; see 3 and 4.

### 2. Enclosures and precision reduction

Record: [enclosure scoping](FIXED52_ENCLOSURE_ROUTE_SCOPING_2026_12_21.md).

- **Established.**
  - BX (Q): the weakest sufficient statement within the current architecture; H drops out and the slack is 1.135%.
  - About 23 bits per O5 datum suffice (C).
- **Ruled out.**
  - Enclosures do not reduce the number of contractions, which is the dominant cost, and the exact data are small integers.
  - Seed truncation, section dropping and family dropping (with Minkowski accounting) all fail (C).
- **Scope.** The frozen trial and its sections; Gram-level enclosures.
- **Open.** None of these routes changes the order of the cost.

### 3. Packed kernel arithmetic

Records: [benchmark](FIXED52_PACKED_BENCHMARK_AND_STRUCTURAL_INQUIRIES_2026_12_21.md) §2; technique T1 in the [atlas](../../../maintenance/knowledge-atlas/FIXED52_REUSABLE_TECHNIQUES_2026_12_21.md).

- **Established (measured).** Lane packing of K vectors under one operator gives 19× and 66× unreduced, and 14× and 44× with reduction (K = 16, 64).
- **Ruled out.** The 100× threshold for O5 at the vector counts O5 supplies. Single-vector Kronecker packing gives 1× once packing is counted.
- **New lesson (2026-12-22, measured).** The kernel caches every intermediate value. Big-number intermediates and long certificates therefore cost about 0.5–1.5 MB per step, and front-end literal elaboration costs memory per literal. Designs must bound both. See the [native seed record](FIXED52_NATIVE_SEED_CHARACTERIZATION_2026_12_22.md) §4.
- **Open.** Workloads with at least 100 vectors per operator.

### 4. Degenerate fixture designs

Records: [benchmark memo](FIXED52_PACKED_BENCHMARK_AND_STRUCTURAL_INQUIRIES_2026_12_21.md) §4; technique T2.

- **Established (exact ranks).** Degenerate fixtures alone cannot identify 18:scalar, 14:tensor, 16:tensor or 18:tensor. The scalar obstructions follow divisibility by Δ, v and Δ·v (A); the tensors fail because I, G and G² coincide.
- **Measured.** A hybrid design needs 3–6 expensive fixtures per family instead of 7 (about 37% fewer). The seed's cyclic dimension is 9–25 at cheap fixtures and 139–151 otherwise.
- **Ruled out.** Order-of-magnitude savings from fixture choice alone.
- **Open.** The 18:tensor greedy count of 6 against a lower bound of 5.

### 5. Structural cancellation

Record: [benchmark memo](FIXED52_PACKED_BENCHMARK_AND_STRUCTURAL_INQUIRIES_2026_12_21.md) §3.

- **Established.**
  - The cancellations are coefficient-contingent (C): per-pair ρ has median 0.93, and the family forms have full rank, so there is no linear identity.
  - Random coefficients give A/M ≈ 340.
  - The frozen trial is the Rayleigh minimizer.
- **Ruled out.** Coefficient-independent identities among the seven families on the 16-section span.
- **Scope.** The span of the frozen sections. Ward identities beyond linear relations among these forms were not tested.

### 6. Variational witnesses and support restrictions

Record: [variational inquiry](FIXED52_SEED_PILOT_VARIATIONAL_AND_DECISION_SUFFICIENCY_2026_12_21.md) §3.

- **Established (exact inertia).**
  - 66A − 25M has exactly one negative direction, with 45 < λ₂ < 45.5.
  - A, H and M are positive definite.
  - No family form is negative semidefinite.
- **Ruled out.**
  - Witnesses with fewer than 16 sections (best 15-section value 0.38013 against 0.37879).
  - Witnesses of lower maximal degree.
- **Scope.** The 16-section span; row-level re-weighting is untested.
- **Open.** A materially different trial, whose cost has not been scoped.

### 7. Seed characterization and representation correspondence

Records: [native seed record](FIXED52_NATIVE_SEED_CHARACTERIZATION_2026_12_22.md) and [variational memo](FIXED52_SEED_PILOT_VARIATIONAL_AND_DECISION_SUFFICIENCY_2026_12_21.md) §2.

- **Established.**
  - Colour invariance is `originalSeed_actualGauge_fixed` (BE R3, Q).
  - Uniqueness in the adapted model with exactly Lean's generator set (C).
  - New: uniqueness in Lean's **native** basis with Gaussian-integer coefficients. The qualified seed satisfies all 5.5M equations exactly and lies on the certified line (C).
  - A sound Lean checker for the F_p elimination (L).
- **Ruled out.**
  - Union-find with only the 10 Lean generators in the native basis stalls at 18,016 roots (C). The commutator equations are needed.
  - Sequential-state kernel checking at full size within 4 GB (measured).
- **Open.** The formal derivation of the equations from Lean's `planeK` and colour operators, and the instantiation of rank lifting.

## Reusable results (discoverable)

The [knowledge-atlas technique record](../../../maintenance/knowledge-atlas/FIXED52_REUSABLE_TECHNIQUES_2026_12_21.md) holds T1–T3, the negative results N1, and (from 2026-12-22) T4–T5: native-basis invariant counting and static certificates.

## Governance notes

- Native O5 remains unauthorized; nothing here computed it.
- Lean was used where it adds verification value: checker soundness, endpoint implications and rank lifting. Analysis and inexpensive Python decided the questions about routes.

**Update (2026-12-22, later):** seed characterization is now a local Lean theorem (uniqueness **L**, existence **Q**); see [FIXED52_NATIVE_SEED_UNIQUENESS_LOCAL_2026_12_22.md](FIXED52_NATIVE_SEED_UNIQUENESS_LOCAL_2026_12_22.md). Native O5 is unchanged and still deferred.


**Update (2026-12-29):** [bounded literal packed-anchor pilot](../../../zero-modes-20261223/FIXED52_PACKED_ANCHOR_PILOT_2026_12_29.md) (A+C). Reuses FIXED52-E, packed seed records and carrier, AL/gauge covariance and BY invariance; 110 exact frozen mass/y rank-one check values, 3 trace predictions, six proposed global low-degree mass/tau identities. Not a workaround to the full-fixture rank obstruction in §4 or kernel cache limits in §3. No native source identity in this pilot yet; no general O5 run.


**Update (2026-12-30):** [first source identities L](../../../zero-modes-claude-anchor-20261229/ANCHOR_MOMENT_AND_FIRST_SOURCE_IDENTITIES_2026_12_29.md) and [Casimir/Ward reductions A+C](../../../zero-modes-20261223/FIXED52_CASIMIR_WARD_REDUCTIONS_2026_12_30.md). Six global mass/tau identities, but original rowPair consumer not bound. Lead independently checked all 194,580 quartic and 729 correction coefficient sites against literal gamma. New right-degree-one beta dependencies on mass (32 ordered records), low-degree mass/tau/y predictions. General t shifts may increase core cost. None circumvents generic fixture rank or memory obstructions; full O5 remains open.

## December 30 continuation

[Casimir/Ward source identities](../../../zero-modes-claude-ward-20261230/CASIMIR_WARD_AND_LOW_DEGREE_SOURCE_IDENTITIES_2026_12_30.md) (L) and [literal eight-triangle packed moments](../../../zero-modes-20261223/FIXED52_TRIANGLE_PACKED_MOMENTS_2026_12_30.md) (A+C). The original consumer bridge is available; pure-S moment polynomials through degree 12 reproduce all 110 unordered mass/y records exactly using 18 signed real tensor representatives. This does not remove the remaining O5 premises, especially Phi/H3 and derivative insertions. Original trial remains the target. Next native m6 pilot; do not launch full O5.

## December 30 — complete mass/y reconstruction

[Triangle moments and parity](../../../zero-modes-claude-triangle-20261230/TRIANGLE_MOMENTS_AND_PARITY_2026_12_30.md) (L), [joint Phi/H3 compression](../../../zero-modes-20261223/FIXED52_TRIANGLE_MIXED_CORES_2026_12_30.md) (A+C). All 272 unordered mass/y records and 696 rational coefficients reproduced from literal diagonal reduced fields, with raw/tensor agreement. Native mixed coefficient binding still required; remaining derivative/insertion families open. Do not start full O5 or a gate.

## December 30 — remaining derivative and insertion families reconstructed

[Derivative checkpoint](../../../zero-modes-20261223/FIXED52_TRIANGLE_DERIVATIVES_2026_12_30.md). All seven frozen O5 families now have exact source-based polynomial reconstructions: 1312 records, 4111 nonzero rational coefficients. New ν/t/v use the same 18 triangle tensors; τ/β use exact sparse bilinear angular transitions and generic diagonal interpolation, including excluded holdouts. Status A+C only, no new L premises, no full O5, no zero mode, no gate. Next native binding after mixed cores; reuse the preserved scripts and receipts, not the legacy full-carrier approach.

## December 30 — mixed-core native binding and consumer dependencies

[Continuation](../../../zero-modes-20261223/FIXED52_CONSUMER_DEPENDENCIES_2026_12_30.md). Assistant's mixed-core branch `089109138d885207d8bc5750890c21fca3d8f92f` integrated unchanged (L): all 512 ordered mass/Yukawa premises, 156 new; 62 source hashes and 18 joint tensor digests match the receipts. 792/1024 of the first four families now proved. New A+C dependency audit: ν product rule from proved mass halves directed checks; skew t cancels same-width pairs in the weighted energy. Full consumer first; aggregate fallback only if needed. Next ν/t/v and remaining degree-one β Ward pairs. Tau/beta angular work and literal margin remain open. No independent Lead Lean replay, gate, new Q, or zero mode.

## December 30 — shared angular calculation

[Angular block reduction](../../../zero-modes-20261223/FIXED52_ANGULAR_BLOCKS_2026_12_30.md). The same four-block calculation reconstructs all 392 archived τ/β records. A second route recovers all 512 ordered entries from 20 τ and 30 β inputs plus the directional and moment data. Both incoming occupation levels matter. The ordered rectangular pilot agrees with sorted coordinates in the two largest groups. A+C only. No new native premises or gate. Finish ν/t/v before benchmarking the native angular calculation.

## December 30 — directional families closed (L)

[Directional integration and final consumer](../../../zero-modes-20261223/FIXED52_DIRECTIONAL_AND_ENDPOINT_2026_12_30.md): Assistant `1e4a1045ee4e78e8b48634c9f9d5dca688a8fd17` (L), all 41 source hashes match receipt; ν/t/v fully closed and 8 additional beta premises. 1,568/1,792 ordered premises, only 112 tau and 112 beta open. BW already supplies the exact existence implication and scalar margin conditional on O5; checked current source pins and rational chunk sums (C). Next benchmark the spare-row two-incoming-level map, then discharge tau/beta and compose BW directly. No independent Lead Lean replay, no new Q, no existence or gate.

## December 31 — unconditional local existence (L)

[FIXED52 local existence and model audit](../../../zero-modes-20261223/FIXED52_LOCAL_EXISTENCE_2026_12_31.md): Assistant `e202c86e4004e5e811b02105d8dfeb0f43eba3a1` (L), 118 source hashes and recorded checker exits match; all seven families, 1792 ordered O5 premises, and unconditional `FCP.Fixed52End.fixed52_nonzero_kernel`. No remaining O5 hypothesis. Lead compared 14 model/consumer source blobs to BW and reviewed statements; no independent Lean replay. Next: archive custody/source regeneration and independent full closure review/replay. BU artifact expires 2027-03-19. No new Q or gate, no physical claim.
