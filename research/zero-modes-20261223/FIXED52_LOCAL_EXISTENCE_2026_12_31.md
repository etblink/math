# FIXED52: unconditional local existence and source-scope audit

December 31, 2026 Pacific. Project Lead. Baseline `7b89871adbce2a7a63c8594d37446a5f41732f3f`. Assistant commit `e202c86e4004e5e811b02105d8dfeb0f43eba3a1`. **L — local strict Lean, not qualified.** The new result removes all O5 hypotheses from the BW existence statement. Independent build, statement review and qualification remain open; no physical or priority claim.

## 1. Delivery and exact statement

[Assistant report](../zero-modes-claude-angular-20261230/ANGULAR_FAMILIES_AND_COMPOSITION_2026_12_31.md), [receipt](../zero-modes-claude-angular-20261230/LOCAL_RECEIPT_2026_12_31.json), [final declaration](../zero-modes-claude-angular-20261230/lean/Fixed52End.lean), [angular families](../zero-modes-claude-angular-20261230/lean/O5Angular.lean). Added 132 files in one directory (118 Lean). All 118 source SHA-256 digests match the receipt, all 118 recorded checker returns are zero, the root axioms and all-constant scan report only Classical.choice, Quot.sound, propext. Thirteen altered statements/tables rejected (some merely type mismatch; not proofs of falsity); no timeouts recorded as rejections. The same-source scan of the 118 files found no forbidden tokens from the replay script's filter. The Lead did not run Lean or the controls. Receipt reports 1031 donor modules from checkout, 1013 reused at the final segment, 117 candidates from the earlier segment. The Assistant reports compiling 28 BW consumer modules across replay segments, not independently timed here. No donor-wide checker run.

`FCP.Fixed52End.fixed52_nonzero_kernel` states
```lean
∃ k : (FCP.BFSSSU2PhysicalDomainL6H5E8BE.originalMinimalPhysicalNormalizedHamiltonian
        FCP.BFSSSU2GaugeG1A.pairedAlgebraData FCP.BFSSSU2GaugeG4J.pairedGaugeData).domain,
  FCP.BFSSSU2PhysicalDomainL6H5E8BE.originalMinimalPhysicalNormalizedHamiltonian
    FCP.BFSSSU2GaugeG1A.pairedAlgebraData FCP.BFSSSU2GaugeG4J.pairedGaugeData k = 0 ∧
  (k : FCP.BFSSSU2GaugeG4J.pairedGaugeData.physicalSpace) ≠ 0
```
There are no free hypotheses or variables. The proof applies BW `fixed52_conditional_nonzero_kernel 1` to the mass, y, tau, nu, t, beta, v roots, in the exact order. `O5Angular.O5_tau_all`, `O5_beta_all` state universal pointwise identities with N=1, including the factor 2 on the beta RHS. All 1792 ordered premises covered. This is not a derivation from the spectral set alone. Nor is it a new numerical margin. Source inspection confirms the final composition, not the correctness of every intervening proof or compiled object.

Sampled the angular proof route: `HomPoly` establishes actual homogeneous polynomial structure, `TauBeta` states the invariance and exact finite reconstruction lemmas, `CoreTB` binds the core tables, `SecTB` and `SecEnd` assemble section rows using native directional identities. `Bench123` has explicit kernel decision statements rejecting the omission of each incoming level, subtraction rather than addition, and wrong phase. No new independent core/table computation in this session. The prior A+C block computation independently agrees with the reported pilot apart from the stated beta sign convention. The 50-input alternative is still analytical and unnecessary for this route.

## 2. Model statement audit: what the named objects mean

Read the literal definitions, not only namespace or comments. Fourteen relevant source blobs are unchanged from the tested BW commit `bd69da1b6e01fe180f7f810aaefd73b320cbdc8e` (paths/digests in [audit JSON](local_existence_integration_audit.json)).

- `Core.lean`: `Boson 2 = EuclideanSpace ℝ (Fin 9 × Fin 3)`, dimension 27; `Fermion 2 = EuclideanSpace ℂ (Fin (2^24))`. `FullL2 2` is square-integrable over Lebesgue volume, not finite-dimensional truncation of the bosonic space. `AlgebraData.charge` uses -i gamma times coordinate derivatives and the quadratic potential with 1/2 structure constants and gammaTwo. `chargeVector` is the sixteen-component original charge. `coreForm` is its sum of squared norms divided by 16.
- `SU2BFSSFullAlgebraDataProbe` and `SU2BFSSG1APairedThetaProbe`: actual normalized Pauli fields, nine real Clifford matrices, paired 48 self-adjoint Majorana operators on 24 Fock modes, irreducible CAR with delta-one normalization. `pairedAlgebraData` is a complete AlgebraData 2 object, not a free assumption or replacement type.
- `GaugeCore.lean` and `SU2BFSSG4JExactGaugeDataAssemblyProbe`: gauge group SU(2); boson and fermion isometric actions satisfy adjoint covariance. Physical space is the intersection over every g of the kernels of bosonPullback(g) − fiberAction(g), a closed submodule of FullL2. This is the actual gauge-equivariance condition in the convention of the repository, not merely rotation invariance.
- AU `originalMinimalCoreGraph` is the range of the pair of original coreToL2 and chargeVector restricted to G.invariantCore. `originalMinimalClosedGraph` is its topological closure. AY rebases this graph to the actual physical input and PiLp 2 of sixteen FullL2 outputs. No alternate deformed charge or maximal-domain alias is inserted. BA addresses domain density; BB the Hilbert adjoint; BC defines natural composition on precisely its natural domain. BD states genuine self-adjointness.
- BE `originalMinimalPhysicalNormalizedHamiltonian` is explicitly (1/16) times the original charge adjoint-square; its domain is unchanged and it has the stated weak-form characterization and self-adjointness. This is a closed operator on the physical Hilbert space, not just a differential expression or finite matrix eigenvalue.
- `BFSSCSQF2OriginalCommonSquare`: source blob matches the qualified CSQ-F2 receipt. The already-qualified `paired_core_closure_common_square` identifies the natural square of each original individual core closure with precisely this H₀, including domain and action. This supports the interpretation of a zero vector as a supersymmetric zero state (kernel of each closed charge, by self-adjointness); the new root itself only proves the Hamiltonian statement.

Thus the precise candidate is a nonzero normalizable zero-energy eigenvector of the **relative paired SU(2) BFSS physical Hamiltonian defined in this development**. There is no center-of-mass L² assertion, no gauge group N>2, no uniqueness, no sharp gap of the full operator (CLA6 gives [0,∞)), and no physical validation. This is a source-definition comparison, not an independent kernel replay or comparison to every external convention for BFSS.

## 3. Reproduction and the remaining trust boundary

[Audit JSON](local_existence_integration_audit.json). From a checkout of the Assistant commit (or this unchanged integration), the source SHA-256 comparisons are reproducible by:
```python
import hashlib, json
from pathlib import Path
p = Path("research/zero-modes-claude-angular-20261230")
r = json.loads((p/"LOCAL_RECEIPT_2026_12_31.json").read_text())
assert len(r["sources_sha256"]) == len(r["leanchecker"]) == 118
for m, h in r["sources_sha256"].items():
    assert hashlib.sha256((p/"lean"/(m+".lean")).read_bytes()).hexdigest() == h
    assert r["leanchecker"][m] == 0
assert set(r["axioms"]["FCP.Fixed52End.fixed52_nonzero_kernel"]) == {
    "Classical.choice", "Quot.sound", "propext"}
```
For the model pins, use `git ls-tree <commit> -- <path>` at each recorded revision to reproduce the blob checks. Independent executable reproduction is distinct from this identity audit.

Existing `tools/replay_local.py` restores all 6182 precisely hashed BU archive objects, compiles the other donor modules, and checks the 118 candidates; with --reuse it can keep prior segment objects. An empty output directory **still restores archive objects rather than rebuilding them from source**, and --check only checks candidates. It is therefore not by itself the full independent from-source replay requested in Claude's report. Use a fresh machine and output roots, source-first closure enumeration including generated modules, record per-module source/import identity and checker exits. Replay the entire relevant non-Mathlib closure (with a pinned trusted Lean/Mathlib base), not only the last wrapper. Donor warnings and any policy exceptions must be explicit; no unreviewed proof modifications. Archive-restored donor replay is a useful intermediate check if generation cannot yet complete, but label it as such.

## 4. Archive custody and source recovery

Provider metadata was checked directly on December 31. The BU ZIP is unexpired: [run 50520343201](https://github.com/etblink/math/actions/runs/50520343201), artifact 17327040900, exactly 1,240,024,073 bytes, SHA256 `be88ab591dcae427270ee570f88312e7a6c5bda02ed1d45e3f3439d94efccafc`, expiry 2027-03-19 17:56:59 UTC. This equals the Assistant receipt. The older [custody run 50510177934](https://github.com/etblink/math/actions/runs/50510177934) artifact 17318936734 (1,706,348,525 bytes, digest `8f5f0b9ff7f1e996638f5f58ddb5ded400c882daa3106e2d4ec3588f4ff73a20`) also expires March 19; not a permanent backup. Provider metadata and hashes, not downloaded/inspected ZIP bytes in this session.

Direct source-less import in final receipt: `diagnostics.BFSSFixed52GlobalAudit`. Earlier directional receipt additionally identifies the transitive `diagnostics.Fixed52ExchangeChunks.GlobalConsumer`. Do not infer those are the *only* archive-only modules in the entire closure from the direct list. Enumerate transitively from archive import lists; recover original generated source from pinned historical workflows and generators (BU and custody records give their ancestry), verify output, and preserve it or the fully reproducible generation inputs. Do not change the theorem or silently replace the seed. First secure a durable copy of the original ZIP (and custody backup, if available) outside expiring CI storage and verify SHA256; no need to put a 1.24 GB ZIP in Git history. Record the actual durable location and verification after successful preservation.

## 5. Next priorities

1. Retain both exact source and archive evidence. Ask the Assistant (author) to recover source and produce a source-first build recipe. Preserve existing source/receipt unchanged and isolate reconstruction.
2. Independent reviewer, preferably a fresh researcher/model on a distinct machine: attack the model identity, BW bridge, seed, normalization and exact reconstruction; clean source-first build and checker of whole relevant closure with pinned toolchain. Do not use author object cache as the independent proof. If source recovery is unfinished, precisely distinguish archive-backed independent replay from full source reproduction.
3. Only after these checks consider one minimal qualification contract, with exact theorem, source pins, scope and meaningful controls. No gate or workflow dispatched in this integration. The first unconditional native proof is L, not yet Q, and not a claim of priority or empirical confirmation.
