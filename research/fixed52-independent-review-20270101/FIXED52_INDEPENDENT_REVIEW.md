# Independent review: `FCP.Fixed52End.fixed52_nonzero_kernel`

2027-01-01. Reviewer: Claude (Opus 5.6), separate cloud machine. Candidate `7cf3253a14cd603bec4996f34c0440f970d4ff2c`, directory `research/fixed52-source-first-20261231/`.
Nothing in the candidate or `main` was changed, pushed or dispatched. The existing status stays **L**.

## Verdict: CONDITIONAL PASS. The replay is incomplete.

| Question | Result |
|---|---|
| Source regeneration, 7,328 sources | **Pass, complete.** Zero digest differences |
| Meaning of the statement (Hilbert space, Hamiltonian, domain) | **Accepted**, with a machine-checked unfolding |
| Proof interfaces (seed, trial, margin, endpoint) | **No unsupported hypothesis found.** Source reading, plus replay of the parts listed in section 3 |
| Compilation | **Incomplete: 913 of 7,328.** No failure, no object difference |
| `leanchecker` | **Incomplete: 913 of 7,328** (216 of 4,864 `Fixed52Generated`). No failure |
| Root theorem compiled here, its full axiom tuple | **Not reached** |

**The reviewer has not yet reproduced the theorem itself.** `Fixed52End` was not compiled here. The condition is completion of section 6. Nothing found so far points to FAIL.

## 1. Environment and custody

- Isolated clean checkout at the commit (tree `4e0d9ae6`), unmodified at the end of every segment. Empty replay directory. No BU archive, author object or CI object was obtained. The repository tracks no `.olean`.
- Lean 4.34.1, commit `5045d005`, official GitHub release archive, SHA-256 `47bf4bbd78f70c2e9670598ab7124d92b6efb7330ff33e5fbb4030f6fd72e4e4`. I could not compare this with GitHub's own asset digest, because the API was blocked.
- Mathlib `d13f23b7` from Mathlib's official cache. Package revisions: `evidence/base_pins.txt`.
- **All 10,744 trusted base objects match the receipt:** list digest `d42b0db9...9738c`, recomputed with my own script.
- 2 cores at 2.3 GHz, 15.7 GB, two workers, budget 12,000 MB.

## 2. Sources: complete

- The historical generators ran in 29 s, without `--unpack` or `--learn`.
- My own verifier shares no code with the candidate's tools. It confirms all 7,328 digests, the exact import closure from the root, no project name in the base, and the list digest `b8e696bb...ae75` of the receipt.
- **Discrepancy in the documentation, harmless.** The generators emit 6,115 modules, not 6,107. Eight are outside the closure: `BFSSFixed52GlobalConsumer`, `Fixed52ColorTemplates.Catalog`, and `B`/`T` 036, 041, 050, which have committed twins.
- No `sorry`, `admit`, `axiom`, `native_decide`, `reduceBool`, `implemented_by`, `extern`, `unsafe`, `skipKernelTC` or `bv_decide` in code. 5,740 modules use `decide +kernel`, which is ordinary kernel reduction.
- Seven modules (`ArrayExpr`, `LeftU`, `SeedData`, `SeedTable`, `SeedTensor`, `PointPowers`, `SwapTable`) build declarations with custom commands. All use the checked `addDecl`.

## 3. Build and checker: partial

I built the modules that carry the meaning first, then a random sample of the certificates (seed fixed before the draw).

| Part | Built and checked |
|---|---|
| Physical space, gauge data, Hamiltonian, self-adjointness | complete cone, 148 modules |
| Hardy endpoint `original_kernel_of_fixed_weighted_trial` | complete cone, 483 |
| Numerical margin `literal_margin` (conditional on its seven identities) | complete cone, 225 |
| Trial in the full Hilbert space, positive mass | complete cone, 187 |
| `Fixed52Generated` | 216 of 4,864: 8 of 512 ranges, one per plane |
| Colour / exchange | group G226 / block 119 |

- The cones overlap. Together 913 modules, 913 `leanchecker` exits 0.
- **All 913 objects equal the author's,** 266 of them also the archived BU objects. Partial list digest `9b221837...c42a`, identical for both sides.
- All 31,037 constants of these modules reach only `propext`, `Classical.choice`, `Quot.sound`.
- **Warning exceptions confirmed:** `BFSSBIL0B...` uses deprecated `ContinuousLinearMap.mul_apply` and `.sum_apply`; `BFSSBIL0C...` uses `.sum_apply` and `.smul_apply`. Two warnings each, nothing else.

### Why the remaining checker runs matter

I compiled a module with a forged proof of `False`, inserted with the kernel check switched off, and `1 = 2` derived from it. Compilation exits 0, and **`#print axioms` reports no axioms**. `leanchecker` rejects it. So compilation and axiom scan are not enough by themselves. The closure contains no such construct, but the author's 4,640 unchecked modules are a real open item, not a formality.

### The replay script

Read in full. Exit codes, `error:`, `declaration uses` and axioms are tested; a checkpoint needs matching source, imports, toolchain and object digest. Controls that I ran:

| Control | Result |
|---|---|
| object damaged by one byte | rebuilt, original digest |
| foreign object in the search path | removed |
| edited working source | restored |
| edited generated source | rejected |
| scan before the full build | refused |

Two small gaps. The script prints the root statement but does not compare it with an expected text, and it does not record the Git commit. My wrapper logs the commit. The final statement must be compared by hand.

## 4. Meaning of the statement: accepted

Read from `Core.lean` and `GaugeCore.lean` upward:

- **Space.** L² functions on R^27 (nine 3-vectors) with values in C^(2^24), restricted to f(gx) = U(g) f(x) for every g in SU(2). The structure fixes U by its action on the 48 Majorana operators and joint continuity.
- **Charges.** Q_α = -i γ^i_αβ θ_βA ∂_iA + ½ f_ABC (½[γ^i,γ^j])_αβ θ_βA x_iB x_jC, with {θ,θ} = 1.
- **Operator.** H = (1/16) T†T. T is the closure of the sixteen charges on smooth compactly supported invariant functions, with the true Hilbert adjoint and its natural domain.

**Machine-checked unfolding.** `evidence/ReviewKernel.lean`, theorem `final_iff`, passes `leanchecker` with the three standard axioms. The literal conclusion is *equivalent* to:

> there is a nonzero ψ in L², equivariant under every g in SU(2), such that (ψ, 0) lies in the closure of {(f, Q_1 f, ..., Q_16 f) : f smooth, compactly supported, invariant}.

So trust in the meaning reduces to the primitive definitions above. A disguised domain or changed operator between them and the theorem is excluded.

**Physics check, independent code.** With nine gamma matrices found by search, {Q_α,Q_β} = 2δ_αβ H + gauge generator, to rounding error, with H = ½p² + ¼ Σ(f x x)² + Yukawa term of coefficient i/2. This is the standard SU(2) model in these units. The factor 1/16 is the average over the sixteen charges.

**Not claimed by the theorem:** uniqueness, a gap, the centre-of-mass factor, N > 2, or any physical validation.

## 5. Proof interfaces

- **Endpoint.** For a unit, rotation-invariant trial with weighted charge output z: some k has Hk = 0 and ‖k‖² ≥ 1 - C‖z‖²/16, C = (36+8√14)/25 < 66/25. The Hardy bound is a proved theorem here, not a premise. Its cone is fully replayed.
- **Margin.** Exact rationals recomputed: (A + H/16)/M = 0.377102 < 25/66 = 0.378788. **The room is 0.44 %.** It is an exact comparison, so a small margin is not a weakness of the proof, but no approximation elsewhere could be tolerated.
- **Seed and trial.** One literal seed feeds the mass, both charge integrals, the domain and the invariance. `literalMass`, `literalH`, `literalA` are the literal integrals of ‖ψ‖², ‖Qψ‖², |x|²‖Qψ‖².
- **Generated certificates.** The 4,864 modules prove one fact: eight rotation generators annihilate the seed. Colour and exchange prove the same for two colour planes. **I tested this independently** in exact integers from the literal table: 19,136 entries, norm² 8,072,064, annihilated by all 36 rotation and 3 colour generators. A non-invariant generator and a coefficient changed by 1 are both detected. This is strong evidence for the unreplayed certificates, not a replacement for them.
- **Final composition.** `Fixed52End` supplies all seven premise families of the consumer, in order, with N = 1. No hypothesis remains in the statement. I read this composition; I did not compile it. I did not inspect the individual proofs of the seven families.

## 6. Exact remaining obligations

1. Compile the remaining **6,415** modules (4,648 `Fixed52Generated`), then `leanchecker` on the same 6,415.
2. Compile the root. Confirm that its printed statement is the one in the published receipt, and its complete transitive axioms.
3. Compare the full object list with `2540a98b...abde` and reach status `LOCAL_SOURCE_FIRST_NOT_QUALIFIED`.
4. In particular the glue read but not replayed here: `WeightedIntegral`, `BFSSFixed52HaarAudit`, `CombinedEndpoint`, `LiteralBoundary`, `ConsumerNTV`, `MixedRecords`, `O5Angular`, `Fixed52End`.

Then the Lead's decision. A second kernel is not required for this review.

## 7. Time and resources

| | This review | Remaining (estimate) |
|---|---|---|
| Build, job time | 3.9 h, peak 11.9 GB | 39 h |
| Checker, job time | 2.7 h, peak 11.8 GB | 31 h |
| Wall time, two cores | 3.7 h in five segments | about 35 h |

This machine takes 1.3 times the author's recorded times. The Generated checker estimate uses my sample.

## 8. Failed attempts and limits

- Segment 000 was stopped by me after 23 modules, to change the order. Its log ends with exit 143.
- The review session restarted once during segment 004. The run was not interrupted.
- My first source verifier stopped on the eight extra modules; corrected. My first versions of `ReviewKernel.lean` timed out; the final one compiles with default limits. My first forged-proof and damaged-byte controls were faulty; the results above are from the corrected ones.
- No end-to-end numerical evaluation of the trial integrals was made.

## 9. Reproduction

```sh
git checkout 7cf3253a14cd603bec4996f34c0440f970d4ff2c
R=research/fixed52-source-first-20261231
python3 -I $R/tools/recover_sources.py ../recovered
python3 -I verify_sources.py . ../recovered/src ../mathlib4 LEAN_PREFIX
python3 -I $R/tools/source_replay.py ../mathlib4 LEAN_PREFIX/bin ../replay --minutes=110   # repeat while it exits 3
python3 -I seed.py lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler
python3 susy.py
lean -DautoImplicit=false ReviewKernel.lean      # LEAN_PATH: replay/obj, Mathlib and its packages
```

`REVIEW_RECEIPT.json` has the machine-readable result. `evidence/modules.tsv` lists every module with its digests and NOT_BUILT or NOT_CHECKED where that applies.
