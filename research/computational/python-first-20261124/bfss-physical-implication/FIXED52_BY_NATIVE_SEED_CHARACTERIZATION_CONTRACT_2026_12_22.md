# FIXED52-BY candidate contract: native seed characterization (2026-12-22)

Project Lead record, prepared at the owner's request of 2026-12-22 09:03 ("strict qualification of the native seed
characterization … the theorem imports and directly consumes the qualified AJ and BE R3 results and the appropriate
nonvanishing theorem"). **Status: R1 RED** (run 51170827078: runner shutdown during the final job's
OAI build; all 309 segments passed; [record](FIXED52_BY_R1_RED_RUNNER_SHUTDOWN_2026_12_22.md)). Not qualified;
redispatch on the current main head recommended (candidate files unchanged since `7fdca37`).

## Target

Candidate [`local-exact/native_uniqueness/NativeSeedCharacterization.lean`](local-exact/native_uniqueness/NativeSeedCharacterization.lean),
namespace `FCP.NativeSeedCharacterization`, on the original fermionic Fock space `Fermion 2` with the original
`pairedAlgebraData`. `Inv v` (from `NativeUniqueness`) is: `planeK pairedAlgebraData i v = 0` for the eight star planes
`i ≠ 8`, and `sourceFiberFermionColorGenerator pairedAlgebraData c v = 0` for `c = 1, 2`.

| Root | Statement |
| --- | --- |
| `seed_inv` | `Inv originalFixed52Seed` |
| `inv_iff_mem_span` | `Inv v ↔ v ∈ Submodule.span ℂ {originalFixed52Seed}` |
| `invariantSubspace_eq_span` | **`invariantSubspace = Submodule.span ℂ {originalFixed52Seed}`** |
| `finrank_invariantSubspace` | `Module.finrank ℂ invariantSubspace = 1` |
| `span_frozenFiber` | `span ℂ {frozenFiber} = span ℂ {originalFixed52Seed}` (the normalisation does not matter) |
| `groupInv_iff_inv` | fixed by every `pairedGaugeData.fermion g` and every `planeUnitary pairedAlgebraData i t` (`i ≠ 8`, `t : ℝ`) ⇔ `Inv v` |
| `groupInv_iff_mem_span` | **group form:** fixed by the actual gauge action and every such plane unitary ⇔ on the seed line |

`invariantSubspace` is the submodule with carrier `{v | Inv v}`. `originalFixed52Seed` is AJ's seed
`(1/√8072064) • packedCarrier literalPackedSeed`; BE R3's `originalSeed_eq_scaled_frozen` identifies it with BC's
`frozenFiber` up to that positive factor (by `rfl`).

### Direct consumption (no externally supplied hypotheses)

| Input | Qualified run | Declaration used inside Lean | Module in the BU closure |
| --- | --- | --- | --- |
| AJ R2 | 48645709860 | `original_fixed52_nonzero_annihilation` (nonvanishing and star planes) | `diagnostics.BFSSFixed52GlobalAudit` |
| BC | 49668732076 | `frozenFiber_two_generators_zero` (colours 2, 1) | `diagnostics.Fixed52ExchangeChunks.NativeBinding` |
| BE R3 | 49907672429 | `originalSeed_eq_scaled_frozen` | `diagnostics.Fixed52ExchangeChunks.SeedKBinding` |
| AK R2 | 48674951212 | `planeUnitary_fixed_of_annihilation` (group form) | `diagnostics.BFSSFixed52ExponentialFixed` |

The nonvanishing theorem consumed is AJ's `original_fixed52_seed_ne_zero` (through `original_fixed52_nonzero_annihilation.1`);
BC's `frozenPacked_nonzero` is the same fact for the unnormalised vector and is not needed. The previous local
theorem `NativeUniquenessFinal.native_seed_characterization` took these facts as hypotheses; it is superseded by
this candidate and kept unchanged as historical L evidence.

The group form (`NativeGroupForm`, new) uses OAI source lemmas built in the same run: HBD62 (R6 GREEN, run 47561373956)
`planeUnitary_hasDerivAt_zero`, G6Z `sourceFermionColorFlow_initial_bound` and `sourceFermionColorFlow_derivative_zero`,
G7K `sourceFermionColorFlow_eq_actualGauge_apply`, H5E8Y `original_source_zyz_exists`. Converse directions are by
uniqueness of derivatives of constant curves; the forward gauge direction is BD's proof for an arbitrary vector.

## What GREEN qualifies, and what it does not

- **Qualified on GREEN (Q).** The common kernel of Lean's eight original star-plane generators and colour generators 1, 2
  on `Fermion 2` is exactly the complex line spanned by the existing seed, and has dimension one; equivalently the vectors
  fixed by the actual SU(2) gauge action and by all plane unitaries in the planes (i, 8) form that line.
- **Not qualified.** Any statement about generators other than these (in particular, no claim that the plane unitaries
  generate a particular group action beyond what is stated); the O5 identities; physical membership, energy or spectrum.
- **No physical claim.** Mathematical qualification implies nothing about physical validity.

## Proof organisation and sharding

The chain is the local proof of 2026-12-22 (record
[FIXED52_NATIVE_SEED_UNIQUENESS_LOCAL_2026_12_22.md](FIXED52_NATIVE_SEED_UNIQUENESS_LOCAL_2026_12_22.md) §2): bracket lemma,
packed equations, coordinates, generator correspondence, support, completeness, exact ℚ(i) certificate, assembly.
35 modules are compiled in the final job (32 chain modules, `ExactLine`, `NativeGroupForm`, the candidate); the 309
certificate segments are compiled in 8 shard jobs.

- **Segments.** `ExactSeg{j}` imports only `NativeCertData` and `NativeTermData`, whose closure is Mathlib plus three
  small local modules, so shard jobs need neither OAI nor the closure. Shard `k` takes `j ≡ k (mod 8)`; 500-record
  segments (`j < 10`, peak about 7.2 GB) run one at a time, 250-record segments two at a time (peak about 4.6 GB each),
  within the 16 GB runner.
- **Custody link.** Each shard compiles the five segment dependencies itself. The final job recompiles them and requires
  byte-identical `.olean` files (compilation with fixed `-R` and flags is deterministic; checked locally), checks every
  segment olean's SHA-256 against its shard summary and the regenerated source, and requires each of the 309 segments
  exactly once.
- **Generated sources.** `NativeCertData.lean` (8.76 MB) is committed compressed
  (`native_uniqueness/certificates/NativeCertData.lean.gz`, deterministic `gzip -n -9`); the segments and `ExactLine`
  are regenerated by `gen_exact_segments.py`. All are byte-pinned (SHA-256 `82cca020…`, `cf4b4e31…`, segment digest
  `46137148…` as in the local receipt). The data's correctness is kernel-checked; the generators are not trusted.

## Pinned inputs

- **Qualifier.** [`local-exact/qualify_fixed52_by_native_seed.py`](local-exact/qualify_fixed52_by_native_seed.py) pins the
  34 committed modules, the compressed data and the segment generator by Git blob, and BW's qualifier blob `490347e7…`.
  It reuses BW's `oai` and `restore` modes unchanged (GREEN in run 50716249847, reused by BX run 50978201610).
- **Workflow.** [`.github/workflows/bfss-fixed52-by-native-seed-characterization-strict.yml`](../../../../.github/workflows/bfss-fixed52-by-native-seed-characterization-strict.yml).
  Dispatch-only and main-only; `candidate_sha == GITHUB_SHA`; workflow identity checked; Lean 4.34.1, Mathlib `d13f23b7`;
  permissions `contents: read`, `actions: read` (the token reads the BU artifact). Actions pinned as in BX; download
  action as in AF/AH.
- **BU closure.** As in BW and BX: run 50520343201, attempt 1, job 155884079610, artifact 17327040900 (1,240,024,073 bytes,
  `sha256:be88ab59…`, expires 2027-03-19). It contains all three consumed diagnostics modules (checked in the restore mode).
- **OAI imports.** Every OAI module the chain imports (LB1C1, W0C2B0N, MSYPackedColor, Fixed52 SparsePlane/PackedPlane/
  PackedSeed/IntegerGather, HBD62, G6Z, G7K, H5E8Y, G4J) lies in the 697-module source closure of BW's 57 targets; the
  preflight checks this, so no new OAI target and no overlap with the closure arise.

## Gate steps (markers)

Shard jobs (8, in parallel): `preflight` → `BFSS_FIXED52_BY_PREFLIGHT_PASS`; `segments OUT k 8` →
`BFSS_FIXED52_BY_SEGMENTS_k_PASS` and `BFSS_FIXED52_BY_SEGMENTS_PASS`. Final job: `preflight`; `oai` →
`BFSS_FIXED52_BY_OAI_PASS`; `restore` → `BFSS_FIXED52_BY_RESTORE_PASS`; `final OUT SEGDIR` → `BFSS_FIXED52_BY_FINAL_PASS`,
35 `MODULE … PASS` lines, then `BFSS_FIXED52_BY_NATIVE_SEED_CHARACTERIZATION_STRICT_PASS`.

Every module: `-DElab.async=false -DautoImplicit=false -DwarningAsError=true`, stock `leanchecker` replay, every
`#print axioms` root only `propext`, `Classical.choice`, `Quot.sound` (`ExactLine.all_checks` uses `propext`,
`Quot.sound`), key roots present, `git diff --exit-code HEAD -- lean`. No `native_decide`; the segments use
`decide +kernel`.

## Local evidence before dispatch (L)

Full local rehearsal on 2026-12-22 with the exact qualifier (2 cores, 15 GB; receipt
[`by_local_rehearsal_receipt.json`](local-exact/native_uniqueness/by_local_rehearsal_receipt.json)):

- `preflight`, `oai`, `restore` (local copy of artifact 17327040900, API metadata checked; 7,748 root entries locally because
  the local lake tree holds extra OAI modules, no overlap) all passed.
- `segments k 8` passed for all eight shards: 1,264–1,395 s each, peak 11.5–12.2 GB per shard session (two 250-record
  segments with their replays at once). All 309 segments compiled and replayed.
- `final` passed: 35 modules compiled and replayed, 2,286 s, peak 12.6 GB (the candidate, which imports the BU closure).
  The five segment dependencies were byte-identical in all eight shards and in the final job.
- Roots: `ExactLine.all_checks` uses `propext`, `Quot.sound`; every other root uses `propext`, `Classical.choice`,
  `Quot.sound`. All seven key roots of the candidate present.

Expected CI time (4 cores, 16 GB): shards about 20–25 min each in parallel; final job about 1.5–2 h, dominated by the
OAI build.

## Preserved routes and provenance

| Route | Status | Where |
| --- | --- | --- |
| F_p union-find certificate (114 segments, kernel-checked) and rank lifting `complex_kernel_trivial_of_mod` | superseded, valid L | commit `86fc00be1`; `NativeRankLifting.lean`, `NativeUFChecker.lean`, `NativeStaticChecker.lean`, `certificates/native_uf_certificate.json.gz`, `static_manifest.json` |
| Exact ℚ(i) elimination certificate | **this candidate** | commits `ed05a8784`, `8ae918edb`; `certificates/native_exact_certificate.json.gz`, `exact/` generators, receipt `native_uniqueness_exact_receipt.json` |
| Local theorem with hypotheses | superseded by this candidate | `NativeUniquenessFinal.lean` (unchanged) |
| Failed designs (typeclass bracket, integer `inZ`, `4^8` tuple filter, 4,096-entry decision, 309-way `omega`) | negative evidence | uniqueness record §§4–5; receipt `runs` |

## Known risks

- Final-job memory: compiling the candidate imports the BU closure (11.6 GB peak locally); modules run sequentially.
- Final job runtime: OAI build (about 60 min in BW) + restore + about 40 min chain compile and replay.
- If BW's qualifier file changes, preflight fails by design.
- The BU artifact expires on 2027-03-19.

## Preliminary scoping for the post-qualification reassessment (A, H; not a result)

The owner asked for a reassessment once BY is qualified, without assuming that the characterization simplifies anything.
What can be said now, before a GREEN:

- **O5 identities.** They are pointwise in the boson configuration `x`: e.g. `rowPair(core seed) l r x = N · massPoly l r x`
  for all `x`. At a fixed `x` the fiber operators are not invariant under the full group, so the line characterization does
  not turn them into one-coordinate eigenvalue reads (that trick needs `T` to commute with the generators: then
  `T seed = λ seed` and `λ = (T seed)(s_R)/seed(s_R)`). The 2026-12-20 singlet analysis reached the same boundary through
  the stabiliser of diagonal `x` (16-dimensional invariant space). **No reduction of O5 is expected from uniqueness alone (A).**
- **What uniqueness does give O5 (A).** Each O5 left side is quadratic in the seed, so the identities hold for one nonzero
  invariant vector iff they hold for all, with `N` scaled by `|λ|²`. Any future O5 attack may therefore use any convenient
  construction of the singlet (for example a closed form from the literature, arXiv:0809.5270) and transfer by uniqueness
  and one coefficient. This removes a dependence on the frozen coefficient table; it does not change the contraction cost.
- **A different route, recorded only as a hypothesis (H).** With a one-dimensional invariant space, the projector onto it is
  `Π = |S⟩⟨S| = ∫ U_g dg`, so every fermionic moment is `⟨S, M S⟩ = Tr(Π M) = ∫ Tr(U_g M) dg`. For Gaussian `U_g` and Majorana
  monomials `M`, `Tr(U_g M)` has a Pfaffian formula, and the group integral reduces to the torus by Weyl's formula. This
  avoids `2^24` vectors entirely but needs formal group integration in Lean; its cost is unscoped. Not pursued; native O5
  stays deferred.
- **W0C2B3.** A GREEN closes the W0C2 track that has been blocked since 2026-11-18 and makes the bracket a qualified lemma
  for later operator-algebra work.
