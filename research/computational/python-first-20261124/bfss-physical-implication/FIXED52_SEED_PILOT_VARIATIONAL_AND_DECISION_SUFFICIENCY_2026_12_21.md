# FIXED52: BX review packet, seed-characterization pilot, variational inquiry, decision sufficiency (2026-12-21, night)

December 21, 2026 Pacific. Owner request of 22:30, items A–E. Evidence labels: **Q** CI-qualified, **L** local strict Lean replay, **A** analytical, **C** computation (exact unless marked float), **H** hypothesis. Mathematical qualification implies nothing physical. Native O5 remains unauthorized, and none was undertaken.

## Summary

| Item | Finding | Label |
| --- | --- | --- |
| A | BX is GREEN in run 50978201610 at `af57257bb`. Qualified: `aux_margin_nonzero_kernel` and four companion roots. An independent review packet is prepared. | Q |
| B, correspondence | The seed's colour invariance is `FCP.BFSSFixed52SeedKBinding.originalSeed_actualGauge_fixed` (BE R3, run 49907672429), not the AM gauge-scalar gate. It comes from annihilation by colour generators c = 1, 2 and a ZYZ Euler factorization. | Q (located and verified by source and blob) |
| B, uniqueness | With exactly the Lean qualified-annihilation set (8 star planes plus colour 1, 2), the solution space has dimension ≤ 1 over F_p. The zero-weight system is one connected block. | C |
| B, pilot | A reflective checker over `ZMod p` with a general soundness theorem checked prefixes of 4,000 and 8,000 facts of the 250,227-fact certificate. Kernel cost is about 8 ms per fact, roughly linear; 569 s of the 900 s budget, peak 1.7 GB. | L |
| C | The 16-section pencil has exactly one negative direction, and its spectral separation is certified exactly (λ₁ ≈ 0.37449, 45 < λ₂ < 45.5). No witness supported on fewer than all 16 sections, or with lower maximal degree, certifies the margin. No family form is negative semidefinite. **A negative-direction witness does not reduce the O5 obligations.** | C |
| D | The lane-packed arithmetic technique and the degenerate-fixture rank obstructions are recorded as reusable knowledge. | record |
| E | A decision-sufficiency case study for FIXED52 is in §6. | demonstrated vs interpretive, separated |

## 1. A: BX qualification

[GREEN record and review packet](FIXED52_BX_AUX_ENDPOINT_GREEN_2026_12_21.md); [preserved job log](fixed52_bx_run_50978201610/job-157379707102.log).

- **Run.** Attempt 1 at the pinned head `af57257bb`. Every step succeeded:
  - all four mode markers;
  - one `MODULE … PASS` line with five roots;
  - the final sentinel `BFSS_FIXED52_BX_AUX_ENDPOINT_STRICT_PASS`.
- **Receipt artifact.** Digest `sha256:d4a462be…`. The artifact host is not on this session's allowlist, so the `.olean` determinism cross-check remains open.
- **Separation from O5.** BX qualifies the implication from a two-integral inequality to a nonzero kernel vector. It qualifies neither the inequality nor any O5 identity.

## 2. B: seed characterization

### 2.1 Existence, uniqueness and representation correspondence are distinct

| Property | Statement | Status |
| --- | --- | --- |
| **Existence** (an invariant seed) | The literal frozen seed is nonzero and annihilated by the 8 star-plane generators `planeK M i` (planes (i, 8)) | Q: AJ R2, run 48645709860 |
| | It is fixed by `planeUnitary M i t` for every t | Q: AK R2, run 48674951212 |
| | It is fixed by `pairedGaugeData.fermion g` for every g | Q: BE R3, run 49907672429, `originalSeed_actualGauge_fixed` |
| | The normalized trial is Haar-fixed and lies in `physicalSpace` | Q: AL, and BU's `BFSSFixed52PhysicalMembership` |
| **Uniqueness** (invariants form a space of dimension ≤ 1) | Common kernel of the computational models of exactly those generators | **C** over F_p, with rank lifting to ℂ (A, audited). Lean pilot of the certificate layer: **L** |
| **Representation correspondence** (the computational generators are Lean's) | Definition-level reading below. Gamma tables: B1 `gamma_int` (L). Adapted modes as Lean θ-combinations with CAR: B1 (L) | A + L; obligations open (§2.3) |

Uniqueness is a statement about the computational model. It transfers to Lean only through the correspondence. Existence is already native.

### 2.2 Colour invariance: the actual declaration

The owner asked that colour invariance be located rather than assumed to come from the gauge-scalar gate. Reading the source:

- The AM gauge-scalar audit (`lean/diagnostics/BFSSFixed52GaugeScalarsAudit.lean`) proves only:
  - **bosonic** gauge-scalar invariance of the row Gram matrix;
  - physical-space membership **conditional** on the hypothesis `OriginalFixed52GaugeEquivariant`.

  It does not supply fermionic colour invariance.
- That hypothesis is discharged in `local-exact/BFSSFixed52PhysicalMembership.lean` (`original_fixed52_gauge_equivariant`). Its proof goes through `BFSSFixed52ActualCoreBinding.originalSeedCore_actualGauge_forward`, which rewrites with **`FCP.BFSSFixed52SeedKBinding.originalSeed_actualGauge_fixed (g : GaugeGroup 2) : pairedGaugeData.fermion g originalFixed52Seed = originalFixed52Seed`**.
- The proof chain:
  1. `frozenFiber_two_generators_zero`: `sourceFiberFermionColorGenerator pairedAlgebraData c frozenFiber = 0` for c = 2 and c = 1, from the packed colour planes (0,1) and (0,2) of the global consumer;
  2. `generator_zero_implies_fiber_flow_fixed`;
  3. `frozenFiber_two_flows_fixed`;
  4. `frozenFiber_gauge_fixed`, via `original_source_zyz_exists` (ZYZ Euler factorization);
  5. `frozenFiber_actualGauge_fixed`;
  6. `originalSeed_actualGauge_fixed`.
- **Qualification.** BE R3 run 49907672429, attempt 1, candidate `de0a4547…`. The BE qualifier's pinned root list includes `originalSeed_actualGauge_fixed` and the five `GaugeBinding` roots. The source blobs of `SeedKBinding` (`d4d5e97b`), `GaugeBinding` (`6e0985cc`) and `NativeBinding` (`f624e513`) are identical at the BE candidate and at current `main`.

**Lean's colour generator (definition reading, A).** `sourceFiberFermionColorGenerator M c = I • sourceFiberFermionColorCurrent M c`. The current is `(−I/2)·Σ_{s,a,b} structureConstant(a,b,c)·θ_{s,a}θ_{s,b}`, and `structureConstant = √2·ε` (`SU2ColorCrossProbe`). So the generator equals √2·Σ_s θ_{s,c+1}θ_{s,c+2}, which is the computational `col_gen(c)` up to a nonzero scalar.

**Lean's rotation generator (definition reading, A).**
- `planeK M i = originalSource48BivectorK (planeMatrix M i) = Σ_{p,q} (A_pq/4)·γ̂_p γ̂_q`, with γ̂ = √2·`majoranaCandidate` = √2·`pairedTheta` = √2·θ.
- `planeMatrix` is colour-diagonal with block `sourceSpinPlaneGenerator i 8 = ½·gammaTwo i 8 = ½·γ_iγ_8` for i ≠ 8 (Clifford).
- So `planeK M i = ¼·Σ_c Σ_{a,b} (γ_iγ_8)_{ab}·θ_{a,c}θ_{b,c}`, the computational `spin_gen(i, 8)` up to a scalar.
- `pairedLabelEquiv` packs (α, A) as mode 3⌊α/2⌋ + A with parity α mod 2. This is the native convention of `ops.py`, whose `perm`/`sign` tables B1 proves equal to `pairedAlgebraData.gamma` (`gamma_int`, L).

**New computation (C, exact mod p).**
- [`export_certificate.py`](local-exact/seed_elimination_pilot/export_certificate.py) rebuilds the uniqueness system with **exactly** the 8 star planes and colour c = 1, 2: the generator set of the qualified annihilation statements.
- Result ([summary](local-exact/seed_elimination_pilot/export_summary.json)): 14,288 zero-weight states, 272,144 equations, and **one free coefficient**.
- The torus weights (planes 01, 34, 56, 78 and colour 0) need no further generators: each is a commutator of two of these, and [A,B]v = A(Bv) − B(Av) = 0 for any common null vector v.
- **Structure.** The zero-weight system is a **single connected block**, and all its states have even parity. There is no smaller decoupled weight block.

### 2.3 Correspondence obligations remaining (A)

- **(i) Generator formulas.** Short Lean lemmas restating `planeK M i` and `sourceFiberFermionColorGenerator` as explicit θ-bilinears. These follow from the definitions above.
- **(ii) θ and modes.** θ relates to the computational Majoranas and adapted modes through B1's `mode`/`gtab` (L, done).
- **(iii) Adapted Fock basis.** An adapted vacuum in `Fermion 2` and the adapted basis vectors; this is open. B1's unnormalized Gaussian-integer modes (norms 8 and 16) suggest choosing scalings so that every equation coefficient lies in ℤ[i]. That would leave the ring map ℤ[i] → F_p alone (H).
- **(iv) Equations in Lean.** The equations must be stated in Lean as the coefficients of the weight components of (i) in the basis (iii); this is open.
- **(v) Lifting F_p to ℂ.** Square submatrix argument: injective mod p, hence a nonzero determinant mod p, hence (`RingHom.map_det`) a nonzero determinant over ℤ[i] ⊂ ℂ. This also needs a primality proof for p = 2147483497. Open, moderate.

### 2.4 Bounded Lean pilot of the elimination certificate (L)

Files: [`SeedElimChecker.lean`](local-exact/seed_elimination_pilot/SeedElimChecker.lean), [generator](local-exact/seed_elimination_pilot/gen_pilot_lean.py), [receipt](local-exact/seed_elimination_pilot/pilot_receipt.json).

**Format.**
- A *fact* is a sparse linear form f over `ZMod 2147483497` with a certificate f = α·row + Σ μ_i·f_i over earlier facts.
- Union-find row steps (kill a root, or merge two roots) and path-compression steps are both facts.
- `check_sound` is proved once:
  - lemmas `dot_ins`, `dot_norm`, `dot_scale`, `dot_flatMap`;
  - a persistent store as a binary trie with `get_good` and `set_good`;
  - the induction `checkAux_sound`.
- Each concrete certificate is then checked by `decide +kernel`, with no `native_decide`. Root axioms are `propext` and `Quot.sound`.

**Block.** Since the system is one block, the pilot used **self-contained prefixes** of the 250,227-fact certificate:

| Prefix | Facts | Row facts | Use terms | Total terms | Elaboration | Replay (stock leanchecker) |
| --- | --- | --- | --- | --- | --- | --- |
| L4000 | 4,000 | 3,954 | 772 | 16.7k | 62.8 s | 55.4 s |
| L8000 | 8,000 | 6,810 | 4,910 | 34.5k | 135.4 s | 80.4 s |

- Compiling the checker took 219 s. Replaying the checker alone took 16.3 s, mostly loading the environment.
- Peak RSS was 1.72 GB throughout. **Correction (2026-12-22): this figure is unreliable.** The watchdog missed the `lean` process launched under `lake env` and measured only lake itself; the true peak is unknown and may have exceeded 4 GB ([details](FIXED52_NATIVE_SEED_CHARACTERIZATION_2026_12_22.md#4-one-full-kernel-certificate-check-authorized-60-min-4-gb)). Times are unaffected. Total time used was 569 s of 900 s. A first 2,000-fact prefix was generated but not run: it contained only two-term rows, so it was not representative.
- **Kernel time.** About 39 s for L4000 and 64 s for L8000, after subtracting the environment load: about 8 ms per fact, near-linear.

**Extrapolation (H).** The full certificate has 250k facts (14,287 row facts and 235,940 compression facts), about 1.0M fact and use terms.
- About 30–40 min of kernel time, plus about 1 h of front-end elaboration, if it is split into chunks to bound memory.
- Union-by-size elimination should shrink the compression facts substantially. This has not been measured.

So the F_p elimination layer of native seed uniqueness is **affordable**: orders of magnitude below native O5. The dominant remaining cost is the correspondence (obligations iii–v), which is formalization effort rather than kernel time.

**Not shown by the pilot.** That the rows are Lean's generator equations; the lifting to ℂ; and the full certificate. The pilot theorem says only that for every c : ℕ → `ZMod p` satisfying the inlined rows, every certified fact vanishes.

## 3. C: variational inquiry

**Question.** Can the existence of a negative variational direction be certified without independently reconstructing all seven contributing forms?

Script: [`variational_witness.py`](local-exact/enclosure_route/variational_witness.py); result: [`variational_witness.json`](local-exact/enclosure_route/variational_witness.json). Exact rational 16×16 section matrices come from the pinned frozen reconstruction; every exact assertion reproduces the audit totals.

**Exact inertia certificates (C).** All computed by rational LDLᵀ and Sylvester's law.

- A, H and M are positive definite.
- `66A − 25M` and `66(A + H/16) − 25M` each have **exactly one** negative eigenvalue (inertia 15 positive, 1 negative).
- The generalized eigenvalues of (A, M):
  - 0.3744878271 < λ₁ < 0.37448782712. The frozen ratio is 0.374487827115822, so the frozen trial is the minimizer to about 10⁻¹¹.
  - **45 < λ₂ < 45.5.** The spectral separation λ₂/λ₁ > 120 survives rigorous certification on the frozen data.
- This is the exact generalized Rayleigh-quotient formulation: the margin holds iff λ₁(A, M) < 25/66 (or < 1/C_H), and the frozen w = 1 is a witness.

**Witnesses with smaller support (C: float scan over all 65,535 section subsets, exact check of the best).**

| Support size | 16 | 15 | 14 | 12 | 10 | 8 | 6 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Best λ_min | 0.37449 | 0.38013 | 0.40315 | 0.572 | 1.098 | 1.655 | 2.217 |

The threshold is 25/66 = 0.37879 (or 1/C_H = 0.37918). **Only the full 16-section span certifies.** The best 15-section witness misses by 0.4%.

| Maximal section degree | 8 | 7 | 6 | 5 |
| --- | --- | --- | --- | --- |
| Best λ_min | 0.37449 | 3.16 | 5.12 | 21.9 |

**Reducing the maximal degree is impossible.** A lower degree would have reduced the expensive fixtures (§4 of the previous record).

**Structurally signed forms (C).** Exact inertia of the family forms:

| Family | mass | τ | β | ν | t | v | y |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Inertia (positive, negative) | (16, 0) | (16, 0) | (15, 1) | (3, 13) | (8, 8) | (8, 8) | (8, 8) |

An upper bound on A(w) could omit a form only if it were negative semidefinite, and none is. The positive families cannot be dropped from an upper bound.

**Answer.**

- **No.** Within the qualified trial span, certifying a negative direction requires evaluating Q at a witness, and every witness must use all 16 sections. Q(w) involves all seven family forms on all 256 pairs.
- The spectral structure is real and rigorously certified: there is one isolated negative direction. It does not reduce the O5 obligations. It makes the decision equivalent to an extremal-eigenvalue statement whose witness is the frozen trial itself.
- Combining the forms into Q = 66A − 25M does not reduce the computational burden, as the owner cautioned. Q is a linear combination of the same seven family forms.
- **Qualified mathematics consulted.**
  - Positivity of A and H agrees with H₀ ≥ 0, from the supersymmetry algebra and the qualified Hardy layer, but positivity gives only lower bounds.
  - The qualified variational principle (G18HBD68E with BX) is exactly the witness route.
  - No qualified identity bounds A(w) from above without the forms.
- **Distinction from earlier inquiries.**
  - The charge-output inquiry reorganized the same contractions to relax precision.
  - The family-cancellation inquiry looked for coefficient-independent identities.
  - This one asks whether the *decision* (existence of a negative direction) has a cheaper certificate than reconstructing the forms. All three answers are negative, for different reasons: precision, structure and support respectively.
- **Not tested.** Witnesses outside the 16-section span (new rows, other widths). Using one would need a new trial with its own Haar-fixedness and literal-integral layers. AL's per-row covariance suggests that any combination of the 52 rows remains Haar-fixed (A, not checked here). Row-level Gram data are not available in the frozen reconstruction.

## 4. D: preserved reusable knowledge

[Knowledge-atlas technique record](../../../maintenance/knowledge-atlas/FIXED52_REUSABLE_TECHNIQUES_2026_12_21.md):

- **Lane-packed kernel arithmetic** for many vectors under one operator: measured 19–66× unreduced and 14–44× reduced, with design rules and failure modes.
- **Exact rank obstructions for degenerate fixtures:** Δ, v and Δ·v divisibility; the tensor (I, G, G²) collapse; per-kind expensive-fixture minima.
- **The reflective elimination checker:** a general soundness proof plus kernel evaluation at about 8 ms per fact.

## 5. Next decisions for the owner

1. Optionally authorize the full F_p certificate in Lean, chunked. Estimated 30–40 min of kernel time; union-by-size first.
2. Optionally authorize the formalization of correspondence obligations (i), (iii), (iv) and (v). This is the substantive remaining work for native seed characterization.
3. Native O5 stays deferred. No variational, enclosure, fixture or packing lever reduces it by orders of magnitude.

## 6. E: decision sufficiency, with FIXED52 as a cost-sensitive inquiry

**Demonstrated (measured or proved here, with labels).**

| Conclusion sought | Information sufficient for it | Size or cost of that information |
| --- | --- | --- |
| A nonzero zero-energy vector (BX premise to conclusion) | One strict inequality between two literal integrals (Q: BX) | Slack 1.135% (C) |
| That inequality | One-sided bounds on A and M at about 0.5% | All seven family forms on all 256 section pairs, about 23 bits each (C). Estimated 10²–10³ kernel-hours at the current design (H) |
| Existence of a negative direction | One witness in the 16-dimensional span | Must use all 16 sections at the maximal degree (C). No reduction |
| Identifiability of the O5 polynomials | Full-rank evaluation design | 3–6 expensive fixtures per family (C exact) |
| Seed uniqueness (F_p layer) | 250k-fact certificate | About 8 ms per fact in the kernel (L pilot), about 30–40 min estimated (H) |
| Seed existence | Annihilation by 8 + 2 generators | Already qualified (Q) |

**Reading (interpretive; not a mathematical result).**

- Decision sufficiency compressed the **statement** twice: from the full energy to the A-only inequality, and from the inequality to an extremal eigenvalue. It did not compress the **evidence** for that statement.
- When the decision is a small residual of large, coefficient-contingent cancellation in a well-separated pencil, the sufficient information is still nearly all of the relations, at moderate precision. Relaxing what is concluded did not relax what must be known.
- By contrast, seed uniqueness is a decision whose sufficient information (a sparse elimination certificate) is genuinely much smaller than the object: dimension 1 out of 14,288 unknowns. This is where native work is affordable.
- The useful distinction, then, is not "decision vs reconstruction" alone. It is whether the decision's sufficient statistic is *structurally* small (uniqueness: sparse, generic) or *numerically* small (margin: a residual of cancellation).

These readings organize the results; they are not claims about mathematics in general.
