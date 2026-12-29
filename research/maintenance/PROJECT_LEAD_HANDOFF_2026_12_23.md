# Project Lead handoff, from December 23, 2026

Continues the [December 19 handoff](PROJECT_LEAD_HANDOFF_2026_12_19.md) (sections 1 to 56, now closed). Position on one page: [current state](../CURRENT_STATE.md).

## 1. Housekeeping audit accepted (2026-12-23, late)

- Audit branch merged; [assessment](HOUSEKEEPING_AUDIT_ASSESSMENT_2026_12_23.md) with checks, answers and decisions.
- **For Claim A:** the sharp rank-two fermion constant is dropped; constants are uniform in the type (A). **New L:** cut-offs in `xᵀx` commute with the generators and keep the cut pieces in the class of `direction_bound` (`AngularCutoff`), so no type projection is needed.
- **Next:** `T ≥ T_n`, `V ≥ V_n` and Fubini for one colour vector. Donors `slice_kinetic_le`, `potential_ge`. Then the cells and the outer region.
- **Custody:** the owner saved and verified all 222 listed ZIPs on December 23 ([record](HOUSEKEEPING_AUDIT_ASSESSMENT_2026_12_23.md), section 4). Still only at GitHub: 39 larger ZIPs (6.8 GB, FIXED52-AJ to BU), first expiry January 9; `download_zips.py --large`.
- **Axiom reports of FIXED52-BV, BW, BX, BY and W0C2B3 read:** 559 raw reports, standard axioms only; all compiled hashes equal the local runs. ZIPs stored; each record has an addendum. No status changed.
- **New habits:** run `network.mjs find` before deriving; replace the current-state page at session end; run `check_navigation.py` before pushing; new qualifiers print axiom reports to the job log.
- No gate prepared or awaiting dispatch. Boundary unchanged: no uniform gap, ground-state existence or uniqueness conclusion.

## 2. The estimate inside a colour cone (2026-12-24)

- **New L** ([route note](../claim-a-20261223/CLAIM_A_ROUTE_2026_12_23.md), [receipt](../claim-a-20261223/lean/LOCAL_RECEIPT_VALLEY_2026_12_24.json)): `valley_bound` and `cell_bound`, for the original charge form `coreForm`. In a cone `|y| ≤ η|u|` around one colour vector, `q(f) ≥ (√2 (N − 2) − Kη) ∫ |u| |f|²`. Modules `ValleyChart`, `ValleyForm`, `ValleyBound`, `CellBound`.
- **Donors reused after a search:** `massless_coreForm_energy` (42325087575), `potential_ge` and `source_potential` (RWEX1), upstream `deformedFermionField_inner_lower`.
- **Claim A itself is still A.** Left: the outer region, the partition into cones, highest-weight vectors for a given type. **Next:** the outer region.
- **Build notes.** Terms with the original fermion field can exhaust the kernel's memory: a bare `.re` makes it evaluate the field on a space of dimension `2^24`. Use a named function for the real part, state inner-product facts for a general index type, and avoid `generalize` on `‖·‖ ^ 2`.
  Run Lean with `-M 9000`; an unlimited run was killed for lack of memory.
- No gate prepared or awaiting dispatch. Boundary unchanged: no uniform gap, ground-state existence or uniqueness conclusion.

## 3. Custody, second round (2026-12-24)

- The owner saved all 39 large archives and the CSQF2 ZIP: 262 ZIPs in his folder.
- **Gap found:** runs of November 24 to 26, and failed runs, were on no list. 37 ZIPs existed nowhere else and begin to expire **December 24, 8:22 pm Pacific**. `download_zips.py --remaining` saves them and 400 later small ones. Details: [assessment, section 4](HOUSEKEEPING_AUDIT_ASSESSMENT_2026_12_23.md).
- Job logs of 135 runs without a log in Git are stored in `housekeeping-20261223/job-logs/UNMATCHED_RUN_LOGS.tar.xz`.

## 4. Claim A inequality in Lean; gate CLA2 prepared (2026-12-24)

- **New L:** `claim_a`, `c ∫ |x| |f|² ≤ q(f) + C ∫ |f|²` for the original charge form on finite-dimensional rotation-stable core spaces with `N = λ₂ + λ₃ ≥ 3`; and `no_orthonormal_sequence`: below any energy there are only finitely
  many orthogonal core states of these types, all types together. Then **`heavy_positive`: one `ε > 0` with `q(f) ≥ ε‖f‖²` on all of them**. Seven new modules, `ColourNet` to `HeavyPositivity`; `AngularCutoff` generalised. [Route note](../claim-a-20261223/CLAIM_A_ROUTE_2026_12_23.md), [contract](../claim-a-20261223/CLA2_CONTRACT_2026_12_24.md).
- **Three planned steps became simpler:** heavy states are orthogonal to invariant vectors by algebra alone, so positivity needs no Haar projection; a Gram identity with a finite net replaced compactness in the outer region, and the top eigenspace of one generator replaced Lie's theorem.
- **Relational Intelligence (RI).** The owner asked for its lessons to be used. Read at `c48a5901`. They chose the tests of the statement (route note): controls inside the gate that must fail, a consumer in upstream terms, a check of paired
  conditions, a witness that the statement is not empty, and a list of shared premises. RI marks none of its results as qualified, and none is used as evidence.
- **Still A:** `N = λ₂ + λ₃` for a named type, the closed form on a sector, compact resolvent. **Wanted:** an independent reading of `claim_a`.
- **CLA2 awaits the owner's dispatch.** No successor gate before it is assessed. Boundary unchanged: no uniform gap, ground-state existence or uniqueness conclusion.
- **Receipts.** `cla2_local_receipt.json` supersedes the `AngularCutoff` entry of the frames receipt: that module was generalised, so its blob changed. The network frontier is updated; the next open item is `KN-CLAIMA-CLOSED`.

## 5. CLA2 GREEN; the heavy sector; gate CLA3 prepared (2026-12-24, second session)

- **CLA2 is GREEN and assessed** from the job log ([receipt](../claim-a-20261223/CLA2_GREEN_2026_12_24.md)). The ZIP is still to be preserved (expires 2027-03-24).
- **Custody closed:** the owner saved all 437 remaining small ZIPs before the first expiry. 699 ZIPs in total. The 187 large ones of failed or unmatched runs stay optional.
- **New L:** `heavy_sector`. The charge form closed from the heavy core functions (all types with `N ≥ 3` together) has discrete spectrum, a smallest eigenvalue `l₀ > 0`, finite multiplicities and complete eigenvectors, and
  the sector is not zero. Seven new modules, `MixedTypes` to `HeavySector`; no qualified module was changed. [Contract](../claim-a-20261223/CLA3_CONTRACT_2026_12_24.md), [route note](../claim-a-20261223/CLAIM_A_ROUTE_2026_12_23.md).
- **Simplification:** mixed types need no orthogonality between types. A negative direction of an invariant form gives a stable subspace, hence a highest-weight vector that violates CLA2.
- **Lean note:** `def`s of operators on `SmoothCore 2` exhaust the kernel. State the algebra for a general module, and hand the concrete operator over as an existential with the properties needed (`exists_hamiltonian`, `exists_coord`).
- **CLA3 awaits the owner's dispatch.** No successor gate before it is assessed. Boundary unchanged: no uniform gap, ground-state existence or uniqueness conclusion for the Hamiltonian.

## 6. Positive eigenvalues of the original Hamiltonian; CLA3 GREEN; gate CLA4 prepared (2026-12-24, third session)

- **CLA2 ZIP verified and stored** ([receipt](../claim-a-20261223/CLA2_GREEN_2026_12_24.md)). 
- **CLA3 is GREEN and assessed** from the job log ([receipt](../claim-a-20261223/CLA3_GREEN_2026_12_24.md), run 51618546968). Its ZIP is still to be preserved (expires 2027-03-24).
- **New L:** `main_theorem`: the original SU(2) Hamiltonian has an orthonormal sequence of eigenvectors with positive eigenvalues tending to infinity. Eight new modules, `KernelSmoothing` to `PositiveEigenvalues`; no earlier module was
  changed. [Record](../claim-a-20261223/POSITIVE_EIGENVALUES_2026_12_24.md).
- **Prior art checked before claiming anything:** it is the main theorem of the October 5 manuscript of family 270, and Bajaj–Lin (arXiv:2611.14512) build on that. New is the machine-checked proof. A web search found the link to family 270; the network did not, because
  the claim was never recorded with its manuscript. The network entry now names it.
- **Simplifications:** a polynomial kernel replaces the Haar average for finite-type approximation; orthogonal splitting of finite-dimensional spaces replaces isotypic projections.
- **Lean note:** to use an upstream theorem about a concrete closed operator, state the argument for any subspace, partial operator and graph (`operator_iff`), then apply it. The direct proof times out.
- **CLA4 awaits the owner's dispatch** ([contract](../claim-a-20261223/CLA4_CONTRACT_2026_12_24.md)). No successor gate before it is assessed. **Wanted:** an independent reading of `main_theorem`.
- Boundary unchanged: no uniform gap, ground-state existence or uniqueness conclusion.

## 7. CLA4 GREEN; light rotation types (2026-12-24, fourth session)

- **CLA3 ZIP verified and stored** ([receipt](../claim-a-20261223/CLA3_GREEN_2026_12_24.md)). **CLA4 is GREEN and assessed** from the job log ([receipt](../claim-a-20261223/CLA4_GREEN_2026_12_24.md), run 51636320709); its ZIP is still to be preserved (expires 2027-03-24).
- **Independent reading:** the RWE Lead passed `main_theorem` and `physical_spectrum` at statement level. No replay, no dependency audit.
- **Light types** ([note](../claim-a-20261223/LIGHT_TYPES_2026_12_24.md)). New **L**: `Partners` (four roots, implications). New **A**: discrete spectrum on all multiplets with `R ≠ (ℓ,0,0,0)`; infinitely many rotation-invariant bound states without assuming a ground
  state. The tensor form `S ⊗ S ⊗ S ⊗` functions behind the second reproduces the known count 2066 exactly (**C**).
- **Earlier work found first:** the November 23 receipt 006 already had the partner transfer, conditionally; two published papers have the scattering statement. The note says what is new.
- **RWE's side question** on section polynomials is answered in outline for later use ([sixth note](../zero-modes-20261223/RETURN_TO_RWE_LEAD_6_2026_12_24.md)): the approximation theorem gives density, not extension; regularity at one wall at a time is enough. The frontier here is unchanged.
- **No gate is prepared.** `Partners` alone is an implication without a witness, so it waits for the witness. **Next:** that witness in Lean; an independent reading of section 3 of the note.
- Boundary unchanged: no uniform gap, ground-state existence or uniqueness conclusion.

## 8. Rotation-invariant bound states; gate CLA5 prepared (2026-12-24, fifth session)

- **CLA4 ZIP verified and stored** ([receipt](../claim-a-20261223/CLA4_GREEN_2026_12_24.md)). CLA1 to CLA4 are complete.
- **New L, no hypotheses:** `NativeSinglets.main_theorem`: infinitely many rotation-invariant eigenvectors of the original `H`, positive energies tending to infinity. Seven new modules, `FiveCharges` to `NativeSinglets`; no earlier module was changed. [Record](../claim-a-20261223/ROTATION_INVARIANT_2026_12_24.md).
- **Simplifications:** a product of five charges satisfies the highest-weight equations by itself, so degree 16, the splitting of the fermions and a large-momentum limit are not needed. Track 1's seed vector gives a value for which one stored coordinate decides that the product is not zero. Disjoint shells give infinitely many energies.
- **Tracks 1 and 2 now meet:** the proof uses the seed's invariance (qualified) but not O5.
- **Gate:** CLA5 consumes one artifact, the BU closure (expires 2027-03-19), with BW's custody check unchanged. Everything else is built from source.
- **Lean notes:** subtraction on `SmoothCore 2` in a `let` breaks unification; wrap it in a definition for a general module (`diff`). Hand `n ↦ w n` to later steps as an opaque sequence with a named predicate (`Witness`). To compile against the seed chain, merge the BU tree and the `lake` tree in one root; Lean takes the first directory that contains the package name.
- **CLA5 awaits the owner's dispatch** ([contract](../claim-a-20261223/CLA5_CONTRACT_2026_12_24.md)). No successor gate before it is assessed.
- Boundary unchanged: no uniform gap, ground-state existence or uniqueness conclusion.

## 9. CLA5 GREEN on attempt 2 (2026-12-24, sixth session)

- **CLA5 is GREEN and assessed** from the job log ([receipt](../claim-a-20261223/CLA5_GREEN_2026_12_24.md), run 51672156549, attempt 2). Its ZIP is verified and stored. The rotation-invariant bound states are **Q**.
- **Attempt 1 was RED by a runner shutdown** in the source build, as in FIXED52-BY R1. New measurement: one module of that build, `BFSSFixed52SeedRecords`, needs 10.3 GB, and six others above 4 GB can run beside it. Memory is the likely cause, not proved. The next qualifier that builds the BW targets should
  build that module alone first.
- No gate is prepared or awaiting dispatch. **Next:** the spectrum of `H` is `[0, ∞)`, in Lean.
- **Scoping of `R = (ℓ,0,0,0)`** ([note, section 4](../claim-a-20261223/LIGHT_TYPES_2026_12_24.md)): published work allows scattering for even `ℓ` only, so our remark about the whole family was too broad and is corrected. The first provable statement is the 1989 theorem on the spectrum; the hard step is a gauge-invariant trial function.
- Boundary unchanged: no uniform gap, ground-state existence or uniqueness conclusion.

## 10. The spectrum of `H` is `[0, ∞)`; gate CLA6 prepared (2026-12-24, seventh session)

- **New L, no hypotheses:** `SpectrumIff.main_theorem`: for real `E`, `H − E` has a bounded inverse on the whole physical space if and only if `E < 0`. Thirteen new modules, `ApproxSpectrum` to `SpectrumIff`; no earlier module was changed. [Record](../claim-a-20261223/SPECTRUM_2026_12_24.md). Known since 1989; new is the machine-checked proof.
- **What it changes:** the statement "no gap conclusion" in earlier records is now replaced by a theorem: there is **no** gap above zero. Existence and uniqueness of a ground state stay open.
- **Simplifications against the plan:** the lowest fermion state is `exp(X(q))` applied to the Fock vacuum, smooth and covariant in the valley direction `q`, so no averaging and no cone charts; the approximate eigenvector is needed for one charge only; a change of variables replaces the Gaussian integrals.
- **Lean notes:** state the whole argument for any space of test functions with a `Setting` structure, and only then bind it to `SmoothCore 2` (`ValleyNear`, `FullSpectrum`). Wrap long hypotheses about the concrete model in a named definition (`NearCore`, `Reached`); passing them unfolded times out. To identify `ColorIndex 2` with `Fin 3`, put the formula in a definition with the index type as a variable (`chargeGen`).
- **Controls:** two first drafts failed only by a name mismatch and were replaced. A control should fail at a mathematical step.
- **CLA6 is GREEN and assessed**, run 51712582034, first attempt ([receipt](../claim-a-20261223/CLA6_GREEN_2026_12_24.md)); ZIP and job log are stored. The result is **Q**. No gate is prepared.
- Candidates after that: discreteness on all multiplets with `R ≠ (ℓ,0,0,0)` in Lean (see section 11), and zero energy, where O5 is the only open premise.

## 11. CLA6 GREEN; the discrete part of `H`; gate CLA7 prepared (2026-12-24, evening)

- **CLA6 assessed GREEN** (run 51712582034): ZIP, job log, blobs, olean hashes and axiom reports all agree with the rehearsal ([receipt](../claim-a-20261223/CLA6_GREEN_2026_12_24.md)). The `has local changes` notices in the logs come from `lake` and also appear in CLA4 and CLA5.
- **New L:** `DiscretePart.main_theorem` ([record](../claim-a-20261223/DISCRETE_PART_2026_12_24.md)). The smallest closed charge-stable space `K` containing the heavy functions reduces `H` and all charges; discrete positive spectrum on `K`; spectrum `[0, ∞)` on the complement; zero-energy states orthogonal to `K`. Three new modules, no earlier module changed.
- **Reusable:** `Reduction.reduce` for any closed symmetric operator and any subspace on which `T ∓ i` can be solved.
- **CLA7 is GREEN and assessed**, run 51737189051, first attempt ([receipt](../claim-a-20261223/CLA7_GREEN_2026_12_24.md)); ZIP and job log are stored. The result is **Q**. No gate is prepared.
- **Next target:** the spectrum of `H` on rotation-invariant states, expected `[0, ∞)`. Outline, meaning and the hard step are in the [light-types note](../claim-a-20261223/LIGHT_TYPES_2026_12_24.md), Next, item 5. Scoping only. Zero energy itself stays with Track 1, where O5 is the only open premise.

## 12. Rotation-invariant spectrum: construction found, obligations fixed (2026-12-25)

- **Owner's constraints (2026-12-24 23:38):** keep CLA5, CLA6 and CLA7 as independent results; the single channel is a hypothesis to establish; explicit bounds, in space and colour together; failed approaches and experiments kept apart from qualified results; no gate before the obligation and the acceptance contract are clear. All are written into the [proof obligation](../invariant-spectrum-20261225/PROOF_OBLIGATION.md).
- **Construction:** `f = e^{ikr} χ(r/L) exp(−V/(√2 r)) p(Y/r) s`, with `V` the potential, `Y` the fermion mass term, `p` a polynomial that keeps the lowest level, `s` the seed. Invariant by construction: no direction is chosen and nothing is averaged. [Proof](../invariant-spectrum-20261225/PROOF.md) (A), explicit constants.
- **Norms need only scaling:** a shell that does not lose mass against the two before it occurs infinitely often, because the mass is bounded below by a power.
- **L:** `ShellMass`, `Levels`, `FilterBound`, `RankOne`, `SeedSum`. The last evaluates the 256-term sum behind the channel: 896, not zero.
- **Next:** S1, the pointwise formula for `H` on gauge-invariant core functions. Most parts are already Q (`literalSingleSpinor`, `normalOrder_apply`, `physicalSquareDifference`). Then S2 and S4 for the original `Y`, and the link in S3. The calculus S6 to S8 is long but elementary.
- **Lean notes:** to evaluate stored seed blocks, write the block as a list of characters, prove it equal to the stored text by `rfl` with a high `maxRecDepth`, and use `decide +kernel` on the list. `aeval` into a noncommutative algebra has no `map_prod`; use induction with `map_mul`.

## 13. Rotation-invariant spectrum proved locally (2026-12-25, second session)

- **Directive of 2026-12-25 00:54:** reuse audit first, then S1 and the rest; no gate prematurely; contract unchanged. Done in that order. [Audit](../invariant-spectrum-20261225/REUSE_AUDIT_2026_12_25.md), [result](../invariant-spectrum-20261225/RESULT_2026_12_25.md).
- **New L, no hypotheses:** `InvariantSpectrum.main` and `main_theorem`. All of S1 to S11 are met locally. 24 modules, clean rebuild, replay of each, standard axioms. **Not Q.**
- **What the audit saved:** the Fixed52 files already had `Y(x)^p s` with gauge and rotation covariance. One new lemma, `field_eq`, connects them with the original fermion field.
- **The channel** is proved through a linear functional that the original field multiplies by `−8√2`. No norm, no choice of phases. Existence only.
- **Next:** the [review request](../invariant-spectrum-20261225/REVIEW_REQUEST_2026_12_25.md), routed by the owner. After that controls, contract and rehearsal for a gate. The gate imports Fixed52 diagnostics modules (`SeedKBinding`, `ActualCoreBinding`, `HaarBridge`, `ExponentialAudit`, `SpatialScalarsAudit`, `PackedSeedAudit`), as CLA5 does for part of them.
- **Lean notes.** (1) Never state algebra on `Fermion 2 →L[ℝ] Fermion 2` directly: instance search evaluates `2^24` and runs out of memory. State it for a generic space, collect the facts in a structure (`Pack`, `Data`), and bind once. `Nontrivial (Fermion 2)` must be given by hand. (2) `maximum recursion depth` on two terms that print the same is usually `ColorIndex 2` against `Fin 3` inside a sum. Convert with a generic lemma (`sum_index`). (3) Second derivatives: `D2` in `LineCalc` handles products and compositions away from the origin.

## 14. Rotation-invariant spectrum: review answered, qualification path fixed (2026-12-26)

- **Request:** the RWE Lead's handoff of 2026-12-26. [Report back](../invariant-spectrum-20261225/REPORT_TO_RWE_2026_12_26.md), for the owner to route. Status stays **L, not Q**.
- **Provenance settled.** The three modules in question come from the CLA5 archive, artifact 17327040900; it also holds every compiled file of the AJ and BI runs, byte for byte. The ten-hour rebuild by Original Claude need not be repeated. [Record](../invariant-spectrum-20261225/DEPENDENCY_PROVENANCE_2026_12_26.md).
- **Supplement adopted** as local evidence ([folder](../invariant-spectrum-20261225/supplement/README.md)): the restriction is self-adjoint, its spectrum is `[0, ∞)`, all 36 planes. New here: `ThirtySixPlanes`, which makes the question "is the group larger than Spin(9)" irrelevant.
- **Waiting for the owner:** (1) approval of the [contract amendment](../invariant-spectrum-20261225/CONTRACT_AMENDMENT_PROPOSAL_2026_12_26.md); (2) routing the [review request](../invariant-spectrum-20261225/REVIEW_REQUEST_SUPPLEMENT_2026_12_26.md) to a reader outside the Claude family.
- **Then, for the gate:** follow `qualify_cla5.py`. Add `ActualCoreBinding`, `HaarBridge`, `ExponentialAudit` and `SpatialScalarsAudit` to its list of archive modules and check their hashes. Checked already: source build and archive have no file in common, and together with the 57 BW targets nothing is missing. Build `BFSSFixed52SeedRecords` alone first. Dispatch before **2027-03-19**, when the archive expires.
- **Lesson: an old compiled file.** My workspace had an early compile of `ZeroModeInvariance` that differed from the receipts. A local receipt should list the hashes of all project imports, not only of the new modules. Compare them with the receipts before relying on a local build.

## 15. Gate RIS1 prepared: spectrum on rotation-invariant states (2026-12-26, second session)

- **Approved by the owner:** amendment A1 to A6 at `653f7eb8`. [Grok's review](../invariant-spectrum-20261225/INDEPENDENT_REVIEW_SUPPLEMENT_2026_12_26.md) of the supplement at that commit: no invalid step.
- **Prepared:** [contract](../invariant-spectrum-20261225/RIS1_CONTRACT_2026_12_26.md), [qualifier](../invariant-spectrum-20261225/qualify_ris1.py), workflow `bfss-ris1-invariant-spectrum-strict.yml`, [rehearsal receipt](../invariant-spectrum-20261225/ris1_local_receipt.json). **GREEN and assessed later the same day, see section 16.**
- **Differences from CLA5's gate:** candidate and supplement are compared with the approved commit; the seven archive modules used are checked by SHA-256; the eight largest upstream modules are built one at a time first, because CLA5's first attempt probably ran out of memory; a control must fail with exactly one error that shows the mismatch.
- **Added to the gate:** `ContractStatements`, which writes M1 to M5 out in plain terms. A check, no new claim.
- **Corrected:** the root-name pattern of earlier qualifiers cuts names that contain a prime (`c'_deriv`). No earlier gate had such a name among its key roots. In `LOCAL_RECEIPT_2026_12_26.json` two names of `Cutoff` are cut for that reason; the rehearsal receipt has them right.
- **After GREEN:** compare the olean hashes with the rehearsal receipt, store ZIP and log, write `RIS1_GREEN_…`, change the network record to a gate record, tell the RWE Lead. **If RED:** read the log first. A runner shutdown is not a mathematical failure; dispatch the same commit again.

## 16. RIS1 GREEN: spectrum on rotation-invariant states qualified (2026-12-26, third session)

- **RIS1 is GREEN and assessed**, run 51972620608, first attempt ([receipt](../invariant-spectrum-20261225/RIS1_GREEN_2026_12_26.md)); ZIP and job log are stored. The result is **Q**, with the scope and limits in the receipt.
- **RWE:** [report after the gate](../invariant-spectrum-20261225/REPORT_TO_RWE_RIS1_2026_12_26.md), for the owner to route.
- **CI cost:** 1 h 48 min. Building the large upstream modules one at a time worked; that step took 38 minutes. `P3AuxHardyG18HBD66CInfinitesimalNonStarCovariance` with its imports took 18 of them.
- **No gate is prepared and no next target is chosen.** Open in this line: multiplets with `R = (ℓ,0,0,0)`, uniqueness of the channel, zero energy.
- **Archive 17327040900 expires on 2027-03-19.** RIS1 no longer needs it. A later gate that imports Fixed52 modules would.

## 17. Even partial waves (2026-12-26, fourth session)

- **New, L, unreviewed:** on the states that rotate like `(Σ_A (x_{0A} + i x_{1A})²)^m` the spectrum of the original SU(2) Hamiltonian is `[0, ∞)`, for every `m`; these spaces are orthogonal. [Result](../partial-waves-20261226/RESULT_2026_12_26.md), seven modules, compiled and replayed. RIS1 is the case `m = 0`.
- **No gate prepared.** Next step is a reader outside the Claude family, then a contract for the owner.
- **RWE coordination:** their RIS1 residual experiment (`8c96cd5c`) does not overlap. The owner got a short answer with references. We have no evaluator of the residual; do not build one here.
- **Lean lessons.** (1) An `abbrev` for a function in the core can stop the unifier on `Fermion 2` and exhaust memory; a `local notation` does not. (2) Do estimates in an abstract Hilbert space with a structure (`PartialWaves.Trial`) and bind the model once. (3) For a rotation type, define the space by the linear relations of one function; no representation theory is needed. (4) Remove your own old compiled files before a final build.
- **Untried ideas:** the same trick with other gauge-invariant functions of `x xᵀ` gives other types only if the function does not vanish on rank one, so only `(2m,0,0,0)` this way. Other light types need the charges applied to `W_m`.

## 18. Review of the spaces `W_m`, contract proposed (2026-12-26)

- Grok's review (`6eab6fd6`) accepted. It lists only `Reducing` of the seven modules as inspected, so the definitions still need a reader: `gate/WaveStatements.lean` writes them out.
- New (L): `WeightSlice.stable_iff`. Do not call `W_m` a sector or a partial wave in statements.
- [EPW1](../partial-waves-20261226/CONTRACT_PROPOSAL_2026_12_26.md) waits for the owner. **Do not write the qualifier or workflow before approval.** Generator from RIS1: 106 modules, same donors, same archive (expires 2027-03-19).
- RIS1 did not keep its compiled files. E4 proposes to inherit the replay by SHA-256.

## 19. Gate EPW1 prepared (2026-12-26)

- Owner approved E1 to E6 at `5aff7fa7`. [Contract](../partial-waves-20261226/EPW1_CONTRACT_2026_12_26.md), qualifier and workflow exist; rehearsed in full, 9 own replays and 106 inherited. **Not run. The result stays L.**
- Before dispatch: the [reading of two files](../partial-waves-20261226/REVIEW_REQUEST_DEFINITIONS_2026_12_26.md). If a statement must change, a new approval and a new rehearsal are needed.
- The preflight fails if `lean/` changes on `main` before the run (E4). Do not touch `lean/` until then.
- In the receipt, say that the replay evidence for inherited modules is that of RIS1.

## 20. EPW1 ran GREEN, not yet qualified (2026-12-26)

- [Run record](../partial-waves-20261226/EPW1_RUN_2026_12_26.md): run 52016781890, receipt and job log stored, all checks passed.
- **E5 is open.** No reading of `WaveStatements` and `WeightSlice` is on record. When it is, write `EPW1_GREEN_…`, set the row in the state page to Q, change the network record to a qualified one, and report to the RWE Project Lead. The report must say that 106 replays are inherited.
- The restriction on `lean/` from section 19 is lifted.

## 21. Reading of the definitions done (2026-12-26)

- Grok: pass with one remark (`c769ed10`), on the rotation convention. Settled by `Convention.action_ae` (L, outside the gate). [Disposition](../partial-waves-20261226/REVIEW_DISPOSITION_DEFINITIONS_2026_12_26.md).
- **Only the owner's approval of a reading after the run is open.** Then do what section 20 says.

## 22. EPW1 qualified (2026-12-26)

- Owner approved the change of E5. [GREEN record](../partial-waves-20261226/EPW1_GREEN_2026_12_26.md), [report to RWE](../partial-waves-20261226/REPORT_TO_RWE_EPW1_2026_12_26.md).
- **Lesson.** When a contract has a condition that must hold before dispatch, give the owner the prompt for the reader together with the commit, not after the run.

## 23. Rotation sectors, even and odd (2026-12-26)

- New (L): [`RotationSector`](../rotation-sectors-20261226/RESULT_EVEN_2026_12_26.md), spectrum `[0, ∞)` on rotation-stable spaces. No separate gate proposed.
- **Next target: odd `ℓ`**, [plan](../rotation-sectors-20261226/PROOF_OBLIGATION_ODD.md). The sign D4 and the count D2 are computed and favourable (C). Start with D2 in Lean.
- **Negative finding:** `ColourPartition.cell` is not invariant under the colour half-turn that reverses its own direction. The plan proposes other cells.
- **Lean lesson.** Rewriting with group associativity inside sums over `PairedRotationGroup` runs out of time; `congrArg` with an explicit function works.

## 24. Odd `ℓ`: fermion part done (2026-12-26)

- RWE accepted EPW1. Reminder given: EPW1 builds on RIS1, so the two are not independent evidence.
- New (L): `CliffordWords`, `LightInvariants`, `LowestLevel`, [record](../rotation-sectors-20261226/LOWEST_LEVEL_2026_12_26.md). D2 and D4 closed. No gate proposed: it is a step, not a result.
- **Next: D1**, with a gap that need not be sharp. New obligation D7: directions other than axis 8.
- **Reusable:** `CliffordWords.word_eq` proves any reordering of anticommuting words by `decide` on lists; `joint` reduces statements to joint eigenvectors of commuting operators with square `-1`.
- **Lean lesson.** `decide` on products of 16x16 integer matrices over all planes exhausts memory; use the Clifford relations, or one plane at a time.

## 25. Odd `ℓ`: gap above the lowest level (2026-12-26)

- New (L): `GaussianGap`, `FrozenGap`, `HeavyModes`, [record](../rotation-sectors-20261226/ENERGY_GAP_2026_12_26.md). D1 is split: abstract gap done, **D1c** and **D1b** open. No gate proposed.
- **D1c, how to start.** `empty_comm` needs `B` and its adjoint to commute with `Σ n_α = 8 − ½ Σ s_α a_α b_α`. For the generators use that `γ_i γ_j` commutes with `γ_8`. For the half-turn treat the pairs `u, u+8`: each factor exchanges `a_u b_u` and `−a_{u+8} b_{u+8}`; `CliffordWords.word_eq` does the signs.
- **Lean lessons.** Prove pair integrals as `lintegral` (no integrability in `θ`), convert at the end. Real inner products on a complex space need `attribute [local instance] InnerProductSpace.complexToReal`.

## 26. Odd `ℓ`: gap for the original frozen energy (2026-12-26)

- New (L): `LevelSymmetry`, `FibreGap`, `SliceGap`, `TurnedLevel`, [record](../rotation-sectors-20261226/SLICE_GAP_2026_12_26.md). D1 closed for direction 8. No gate proposed.
- **Omission in the plan, repaired:** the half-turn moves the slice coordinate `s`; use the colour axis perpendicular to `s`. `odd_component_turned` is the version to use in D3.
- **Next: D3 with D7.** Target statement: for gauge-invariant `v` with `J_{8i} v = ℓ v`, `J_{ab} v = 0`, `ℓ` odd, the vector `∫ exp(−√2 r|z|²/2) v(z, s) dz` satisfies the two hypotheses of `odd_component_turned`. Donors: `QuarterTurn`, `FermionAlgebra`, `Onto` (RIS1).
- **Lean lesson.** With the concrete `pairedAlgebraData` even `rfl` between equal-looking terms on `Fermion 2` exhausts memory. Keep the algebra a variable, state what is needed of it (`Γ⁸`, structure constants) as hypotheses, and insert the concrete algebra in the last line. Split the binding into named lemmas.

## 27. Odd `ℓ`: D3 and D7 (2026-12-26, evening)

- The owner forwarded an independent reuse investigation. [Assessment](../rotation-sectors-20261226/reviews/ASSESSMENT_ODD_HANDOFF_2026_12_26.md): no wrong claim found; phase argument, `generated_eq`, transport and the finite D5 adopted.
- New (L), eleven modules, [record](../rotation-sectors-20261226/ODD_BOUND_2026_12_26.md): `odd_bound`. No gate proposed.
- **Next: D5.** Start with the missing lemma: `g (J_ij f) = J_ij (g f)` for gauge `g` and every core `f`. Then the cone at every `n_j`, the finite partition, and D6 with an abstract coefficient in place of `√2 (N − 2)`.
- **Work is pushed at every compiled step** (owner's advice after a restart). Scripts are in `rotation-sectors-20261226/tools`.
- **Lean lesson.** Prefer statements for every `N` (`AlgebraData N`, `SmoothCore N`); the same proof at `N = 2` with the paired algebra often exhausts memory. If a theorem hangs at a numeral, make the numeral a variable (`o` instead of `8`).

## 28. Odd `ℓ`: D5, D6 and the target (2026-12-26, night)

- New (L): `GaugeCut`, `ExtraCut`, `OddClass`, `OddSpace`, `OddSpectrum`, [result](../rotation-sectors-20261226/RESULT_ODD_2026_12_26.md). **O1 is proved: discrete positive spectrum on odd types.** No gate prepared.
- **My error, corrected:** the "first missing lemma" of the assessment (section 27) is not needed.
- **Next: a formal witness that `oddPhysical` is not zero.** Candidate: `v = Σ_a (x_7a ± i x_8a) L_a (φ(|x|) Y(x) s)`, `L_a` the fermion colour generator, `Y` the field, `s` the seed. It is gauge invariant, of type `ℓ = 1`, and at `x = e_8⊗e_0 + e_0⊗e_1` equals a multiple of `K_{0,2} s`. To prove: `L_a` commutes with rotations, `K_{0,2} s ≠ 0`, and the cyclic module meets the equations (as `HeavyRaise.cyclic_meets`). Infinite dimension follows by varying `φ`.
- Then an outside reading, then a contract for the owner.
- **Lean lesson.** Scalar multiplication on `SmoothCore 2` through an abstract module and through its own instance may not unify. State the conversion for `SmoothCore N`, then specialise.

## 29. Odd `ℓ`: the witness (2026-12-26, late)

- New (L): `VectorFamily`, `OddFamily`, `OddTurn`, `OddNonzero`, [result](../rotation-sectors-20261226/RESULT_ODD_2026_12_26.md). `odd_ne_bot`, `odd_infinite`, `odd_levels`: the odd space is infinite-dimensional and carries infinitely many eigenvalues. Only `ℓ = 1` is exhibited.
- The candidate of section 28 was replaced by `φ(|x|) Y(x_k × x) s`: its covariance follows from what is qualified for `Y`, so no fact about the fermion colour generators is needed.
- **Next: an outside reading** ([prompt](../rotation-sectors-20261226/reviews/PROMPT_ODD_OUTSIDE_READING.md)), then a contract for the owner. No gate prepared.
- **Reusable:** `VectorFamily.isVec_of_planes` (the planes through one axis suffice), `VectorFamily.generated_meets` (one vector satisfying the equations gives a member of the space), `OddNonzero.infinite_of_free`.

## 30. Odd `ℓ`: outside reading, and O1 for each `ℓ` (2026-12-26, night)

- The owner forwarded a Gemini audit. [Assessment](../rotation-sectors-20261226/reviews/ASSESSMENT_GEMINI_ODD_2026_12_26.md). **My error:** the plan said O1 was proved; Lean had less.
- New (L): `EigenSplit`, `OddLevel`, `OddTarget`, and the draft `gate/OddStatements`. O1 holds for each odd `ℓ > 0`, with reduction, spectrum and completeness.
- **Prior work to weigh:** [arXiv:2611.31649](https://arxiv.org/abs/2611.31649) claims asymptotic completeness; if correct it implies that odd sectors have no continuous spectrum. Its proofs were not read. No claim of priority.
- **Next: the owner's decision on [ODS1](../rotation-sectors-20261226/CONTRACT_PROPOSAL_ODD_2026_12_26.md).** Do not build a qualifier before that.
- **Lesson:** before writing "target proved", compare the quantifiers of the target with the Lean statement, word by word.
- **Reusable:** `EigenSplit.spectrum_eq` (any self-adjoint operator, closed span of eigenvectors), `OddTarget.weak_mem` (pattern for completeness without characters).

## 31. ODS1 approved and rehearsed (2026-12-26, late night)

- The owner approved F1 to F5 at `4488190380a1c8baf99cb417b5df55afda5e14f1`. [Contract](../rotation-sectors-20261226/ODS1_CONTRACT_2026_12_26.md), [qualifier](../rotation-sectors-20261226/qualify_ods1.py), dispatch-only workflow. Full local rehearsal passed, [receipt](../rotation-sectors-20261226/ods1_local_receipt.json).
- **Do not dispatch before the reading of `gate/OddStatements.lean` (F4) is recorded in the repository.** For EPW1 it came after the run and needed a change of the contract. When it is in, give the owner the then current SHA of `main`.
- If the reader finds a wrong statement, `OddStatements` changes, and so do its blob, the approved commit and the rehearsal.
- Prior work: arXiv:2611.31649 also says that for `N = 2` eigenvalues accumulate only at zero. Read through machine summaries only.
- **Reusable:** `replayed()` in the qualifier takes replays from several earlier receipts.

## 32. ODS1: the reading of the statements (2026-12-27)

- Gemini read `gate/OddStatements.lean`. [Assessment](../rotation-sectors-20261226/reviews/ASSESSMENT_GEMINI_STATEMENTS_2026_12_27.md): no wrong Lean statement, four places of too broad wording. [Amendment W1 to W6](../rotation-sectors-20261226/ODS1_AMENDMENT_PROPOSAL_2026_12_27.md), wording only, waits for the owner.
- **After approval:** edit the contract and the two headers, run `preflight`, give the owner the SHA of `main`. No new rehearsal: no tested file changes.
- New supplements (L): `OddBridge.negative`, `TurnDerivative.generator`.
- **Lean lesson.** `gen i f = i J_{i8} f` exhausts memory in a file that imports `OddStatements`; it works in a file that imports only `ZeroModeInvariance`, with the same `open` lines and nothing else.

## 33. ODS1 ready for manual dispatch (2026-12-27)

- The owner approved W1 to W6. Contract and the two headers changed, no code, no Lean file. Preflight passed again.
- **Nothing may be pushed to `main` between giving the owner the SHA and his dispatch:** the workflow accepts only the head of `main`.
- After the run: check the receipt as for EPW1, store ZIP and job log, write the GREEN record.

## 34. ODS1 GREEN (2026-12-27)

- Run 52081288842, first attempt, 125 minutes. [Qualification record](../rotation-sectors-20261226/ODS1_GREEN_2026_12_27.md), ZIP and job log stored. [Report for RWE](../rotation-sectors-20261226/REPORT_TO_RWE_ODS1_2026_12_27.md), for the owner to route.
- My time estimate was 90 minutes: the donor build took 46 and the module build with replays 74.
- **Next, by preference:** even `ℓ`. `RotationSector.spectrum_eq` gives `[0, ∞)` on the rotation-stable spaces `V_m` (L, unreviewed). Missing is the counterpart of `OddTarget.weak_mem`: that `V_m` contains every weak highest-weight state of type `(2m,0,0,0)`. State the obligation first; no gate before that.
- arXiv:2611.31649 deserves a proper reading by someone who can judge scattering theory. Until then no claim of priority.

## 35. Even `ℓ` complete, locally (2026-12-27)

- The owner passed on a route by the Mathematics Assistant. The obligation was written first, then proved, and F1 and F2 beyond it. [Result](../rotation-sectors-20261226/RESULT_EVEN_COMPLETE_2026_12_27.md), [assessment](../rotation-sectors-20261226/reviews/ASSESSMENT_ASSISTANT_EVEN_2026_12_27.md). All **L**.
- Twelve new modules in `rotation-sectors-20261226/lean`, replayed, five controls: `tools/replay_even.py`. Compile order is the order in that script; `TurnRot` needs the supplement `TurnDerivative`.
- **Next:** an outside reading of the statements (`EvenTarget.weak_mem`, `EvenSpan.V_eq`, `V_orthogonal`, `RotationSector.spectrum_eq`). A gate only after a proposal that the owner approves. After that the open mathematics is the multiplets with `R = (ℓ,0,0,0)` and zero energy.
- Lean: with concrete `N = 2` types state orbit and derivative arguments abstractly; see the assessment.

## 36. Sectors in the usual sense (2026-12-27)

- Two questions of the Mathematics Assistant led to [the sector result](../rotation-sectors-20261226/RESULT_SECTOR_2026_12_27.md): `SectorAlgebra`, `Sector`, `SectorStatements`; replay and controls in `tools/replay_sector.py`. All **L**. [Assessment](../rotation-sectors-20261226/reviews/ASSESSMENT_ASSISTANT_RESPONSE_2026_12_27.md).
- The Lean files read by an outside reader should be `SectorStatements` and the definitions it unfolds. A gate proposal, if any, comes after that reading and would cover S1 to S7 at once.
- Then: multiplets with `R = (ℓ,0,0,0)` and zero energy.

## 37. Grok's reading, SEC1 proposed (2026-12-27)

- Grok found that `S7` did not state the claim. Fixed, and the same kind of gap in `S6`. [Assessment](../rotation-sectors-20261226/reviews/ASSESSMENT_GROK_SECTOR_2026_12_27.md). Lesson, again: compare each statement with the claim word by word; what stands only in a comment is not stated.
- [SEC1 proposal](../rotation-sectors-20261226/CONTRACT_PROPOSAL_SECTOR_2026_12_27.md): waits for the owner. Nothing else is prepared. Before dispatch S6a to S7d need an outside reading.

## 38. SEC1 approved and rehearsed (2026-12-27)

- The owner approved F1 to F5 at `d0326a2a3dd5189d0003c7f34f2c1b81abb5e6eb`. [Contract](../rotation-sectors-20261226/SEC1_CONTRACT_2026_12_27.md), `qualify_sec1.py`, dispatch-only workflow, [rehearsal receipt](../rotation-sectors-20261226/sec1_local_receipt.json). Waiting for manual dispatch.
- F4 was met before dispatch: Grok for S1 to S5, the Mathematics Assistant for S6a to S7d. The assistant suggested part of the route; the contract says so.
- **After the run:** check the receipt as for ODS1 (digest, blobs, olean hashes against `sec1_local_receipt.json`, 17 own replays, controls, job log), store ZIP and job log, write `SEC1_GREEN_…`, change the contract status, and turn `LOC-SECTOR` and `LOC-EVEN-COMPLETE` into a gate record. Until then the even result stays **L**.

## 39. SEC1 GREEN (2026-12-27)

- Run 52167894368, first attempt, 122 minutes. [Qualification record](../rotation-sectors-20261226/SEC1_GREEN_2026_12_27.md), ZIP and job log stored. [Report for RWE](../rotation-sectors-20261226/REPORT_TO_RWE_SEC1_2026_12_27.md), for the owner to route: it lifts the caution about "whole sector" in the ODS1 report.
- The types `(ℓ,0,0,0)` are finished as far as the spectrum as a set is concerned. For even `ℓ` nothing is known about the kind of spectrum.
- **Next:** the multiplets with `R = (ℓ,0,0,0)` and zero energy ([light types](../claim-a-20261223/LIGHT_TYPES_2026_12_24.md), section 4). First compare exactly with CLA5 and CLA7, then state the obligation. No gate before that.

## 40. The discrete part with the odd sectors (2026-12-27)

- [Result](../multiplets-20261227/RESULT_2026_12_27.md), all **L**. `ChargeClosure.Setting` is generic in the family of eigenvectors, so heavy and odd types go in together. The odd multiplets, thought to need a new idea on 2026-12-24, are settled by a tensor product.
- The Mathematics Assistant works on a branch of its own, `research/triangular-structure-20261227`. Its three notes on odd-sector counting are [assessed](../multiplets-20261227/reviews/ASSESSMENT_ASSISTANT_ODD_COUNTING_2026_12_27.md): two are now in Lean, the Weyl law stays **A**. Do not merge or write to that branch.
- Lean, again: with concrete `N = 2` types, `rot M 8 7 f = w f` and pointwise formulas must be prepared in a small file (`SpinSplit`), numbers such as the norm of a fermion operator hidden behind a definition, and `by simp` on `coreToL2` avoided.
- **Next:** an outside reading of `ExtendedPart.main_theorem` and `AngularGrowth.growth`; then the even multiplets. For `R = (2,0,0,0)` the spectrum `[0, ∞)` follows from RIS1 (A).

## 41. Grok's reading of `K⁺`, DPO1 proposed (2026-12-28)

- [Assessment](../multiplets-20261227/reviews/ASSESSMENT_GROK_MULTIPLETS_2026_12_28.md). M1 to M5 stand. Fixed: the spectra are now stated (`PartSpectrum`, which works for any `DiscretePart`); the axis condition; a file header; and my proof about multiplet labels, now [written in full](../multiplets-20261227/MULTIPLET_LABELS_2026_12_28.md). Lesson: at positive energy the spectrum may be continuous, so argue on spectral windows of `H`, not with eigenvectors.
- [DPO1 proposal](../multiplets-20261227/CONTRACT_PROPOSAL_DPO1_2026_12_28.md): waits for the owner. No qualifier. Before dispatch, D1 to D9 need an outside reading.
- Lean: `lean -M 9000` is too small for modules that import `ExtendedPart`; peak memory is 9.0 GB, mostly mapped files. Use 13000. After a restart of the container read all `.olean` files once in parallel (20 s), otherwise the first import takes minutes.
- **Next:** the even multiplets, obligation first.

## 42. Second reading (2026-12-28)

- [Assessment](../multiplets-20261227/reviews/ASSESSMENT_GROK_DPO1_2026_12_28.md). D1 to D9 stand; F4 of DPO1 is met as long as `PartStatements` and `PartSpectrum` do not change. The note on labels is completed; its main missing step, that rotations commute with `H`, was already qualified (`PartialWaves.actP_commutes`). Lesson: before writing "follows from covariance", search for the commutation theorem and cite it.
- DPO1 still waits for the owner's explicit approval. No qualifier or workflow exists.
- **Next, for the even multiplets:** section 6 of the [note](../multiplets-20261227/MULTIPLET_LABELS_2026_12_28.md) gives three labels at a time. To separate them: the type `(ℓ,1,0,0)` belongs to one even label only (section 7, exact for `ℓ ≤ 10`). Prove that for all even `ℓ ≥ 2`, then find trial functions of this type, perhaps by letting two charges act on those of RIS1. Obligation first.

## 43. DPO1 approved; isolation proved for all positive even labels (2026-12-28)

- The owner approved F1 to F5 at `05a446190df0a58daeedd46b896372ce97c429e5`. [Contract](../multiplets-20261227/DPO1_CONTRACT_2026_12_28.md), `qualify_dpo1.py`, dispatch-only workflow `bfss-dpo1-discrete-part-strict.yml`. Rehearsal passed; waiting for manual dispatch. After the run: check the receipt as for SEC1 against `dpo1_local_receipt.json`, 5 own replays, store ZIP and job log, write `DPO1_GREEN_…`. **Do not change `PartStatements` or `PartSpectrum`**: F4 rests on the read version.
- The Mathematics Assistant proved the isolation of section 7 for every even `ℓ ≥ 2`; [checked](../multiplets-20261227/reviews/ASSESSMENT_ASSISTANT_ISOLATION_2026_12_28.md) and used in the note. It is not part of DPO1.
- **Open:** (1) gauge-invariant trial functions of type `(ℓ,1,0,0)`, even `ℓ ≥ 4`, with energies near every `E ≥ 0`; (2) the label 0. [Obligation](../multiplets-20261227/PROOF_OBLIGATION_EVEN_LABELS_2026_12_28.md): project the trial functions of EPW1 on one label; expected shares computed, step E1d open. Test E1d at one point of the valley before any Lean.

## 44. DPO1 GREEN (2026-12-28)

- Run 52367252743, attempt 1, 142 minutes. [Record](../multiplets-20261227/DPO1_GREEN_2026_12_28.md); ZIP and job log stored; [report for RWE](../multiplets-20261227/REPORT_TO_RWE_DPO1_2026_12_28.md) for the owner to route.
- Every file is byte-identical to the rehearsal. New gates can be generated from `qualify_dpo1.py`; add this receipt to its list of replay sources.
- **Next:** test step E1d of the [obligation for the even labels](../multiplets-20261227/PROOF_OBLIGATION_EVEN_LABELS_2026_12_28.md) numerically, before any Lean. No gate is prepared.

## 45. Every even label, analytically (2026-12-28)

- [Proof](../multiplets-20261227/EVEN_LABELS_PROOF_2026_12_28.md) (**A**, one author, unread) of the [obligation](../multiplets-20261227/PROOF_OBLIGATION_EVEN_LABELS_2026_12_28.md), label 0 included. Main idea: `N_β = Σ x_i^A(γ^iθ^A)_β/r` is an exact Clifford algebra at every `x`, and `Q_β(Wf) = kN_βWf + O(1/L)`. Only first commutators with one charge occur.
- [Numerical test](../multiplets-20261227/experiments/README.md): the error is `const/r`, the control grows.
- **Next:** outside reading (request in `reviews/`). Then Lean, starting with Lemma 1: `ValleyVector`, `RankOne`, `AnchorLevels`, `FieldBound` are donors. Step 4 (labels) needs `U_S` as a polynomial in the charges and is the harder part. For the types `(ℓ,1,0,0)` alone it may be avoided. No gate is prepared.

## 46. The even labels read from outside (2026-12-28)

- [Assessment](../multiplets-20261227/reviews/ASSESSMENT_EVEN_LABELS_2026_12_28.md): theorem sound, corrections made, status **A**. The RIS1 proof text had a wrong shell index; Lean was right.
- [Plan for Lean](../multiplets-20261227/FORMALIZATION_PLAN_EVEN_LABELS_2026_12_28.md). **Start:** the obligation with exact statements for stages 1 and 2. Stage 2 uses an explicit trial function made of the `N`'s and needs no spin group or Haar average.
- No gate is prepared.
