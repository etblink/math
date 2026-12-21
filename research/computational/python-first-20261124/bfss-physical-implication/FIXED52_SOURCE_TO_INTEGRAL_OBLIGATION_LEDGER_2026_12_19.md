# FIXED52 source-to-integral obligation ledger (option B)

December 19, 2026 Pacific. Project Lead record, answering refinement 2 of the owner's review instructions. This ledger lists every step between BT's native integrals and the final arithmetic, with one status label each. It separates the seven literal family identities, the explicit hypotheses under option B, from every other obligation. Nothing here is new mathematics. Update the ledger, by dated supersession, whenever a status changes.

**Status labels.**

- **Q**: strictly CI-qualified.
- **L**: local strict Lean elaboration and kernel replay.
- **A**: analytical derivation only.
- **C**: exact computation (Python or C++) with a receipt.
- **H**: explicit hypothesis allowed under option B.
- **U**: unproved native obligation.

The target is BT's `66(literalA + literalH/16) < 25·literalMass`, which BU (**Q**) turns into a nonzero native kernel vector.

## Ledger

| # | Obligation | What it states | Status today | Where |
|---|---|---|---|---|
| O0 | Definitions and weight split | `literalMass`, `literalH`, `literalA` are the native integrals of ‖ψ‖², ‖Qₐψ‖² and ‖x‖²‖Qₐψ‖². The regulated weighted norm splits as ∫‖x‖²‖Qψ‖² + ε²∫‖Qψ‖² | **Q** | BT (`weightedChargeL2_sq_integral_split`, `normalized_weighted_energy_integral`) |
| O1 | Coordinate and measure correspondence | Native `Boson 2 = EuclideanSpace ℝ (SpaceIndex × ColorIndex 2)`, the native `profileSphereMeasure`, and `gaussianProfile w X = ∫ exp(−(a·s − (a−b)|Xn|²)/2)` correspond to the local `Boson`, `law` and `profile`. The 1/2 in the exponent must be tracked, and the integrals transported | Coordinates, sphere measure and profile, including the ½: **L** since 2026-12-19 ([binding](FIXED52_O1_NATIVE_PROFILE_BINDING_LOCAL_REPLAY_2026_12_19.md): `boson_eq`, `law_eq`, `gaussianProfile_eq`, `profile_product`). Transporting the trial's cores belongs with O2/O3: **U** | The local chain's `profile`/`averaged`/`kernel` are bound to the native objects |
| O2 | Trial expansion | ‖ψ(X)‖² = Σ_{r,s} c_r c_s F_r F_s Sᵅ Uᵝ ⟨core_r, core_s⟩, a finite algebraic expansion of the native `trial` | Mass part **L** since 2026-12-19 ([mass bridge](FIXED52_MASS_BRIDGE_LOCAL_REPLAY_2026_12_19.md): `norm_sq_expand`, `mass_term`, `mass_bridge`, for arbitrary cores). H and aux parts: **U** (need O3/O4) | `BFSSFixed52LiteralFirstJet.trial` |
| O3 | Charge action and profile differentiation | Qₐψ = −i/√2 · Tₐ∂ψ + Bₐψ acting on the trial, with ∂ of the averaged profiles as averaged Gaussians times polynomials | Native ingredients are **Q** (BM Gaussian derivative, BN regularity, BO derivative and weighted L²). The explicit pointwise formula is **U** | BM–BO handoffs |
| O4 | Weighted integration-by-parts identity | (1/16)Σ‖√W Qψ‖² = ∫W(½\|∇ψ\|² + Re⟨ψ,(u+Y)ψ⟩) − (1/32)∫∂W·Re⟨ψ,A∂ψ⟩ − Re[i/(16√2)∫∂W⟨ψ,Cψ⟩], with the Clifford facts A+Aᵀ = 32δ, ΣB² = 16u, ΣBT = −C, div C = −16Z/i, and boundary terms killed by Gaussian decay | **A** (derivation) + **C** (abstract Clifford audit `872b58b7`) | [Final audit §3](local-exact/FINAL_ANALYTICAL_AUDIT.md) |
| O5 | **Seven literal family identities** | The pointwise core inner products equal the frozen polynomials in (s, u, v) and the component factors: mass, y, v, τ, β, ν and t. That is 54 family-and-degree cases and 1,312 identities | **C** (exact occupation replay and rank witnesses) + **A** (global polynomial uniqueness) → **H** under option B | [Literal source replay](FIXED52_LITERAL_SOURCE_REPLAY_2026_12_18.md), [rank receipt](fixed52_literal_source_rank_receipt_2026_12_18.json) |
| O6 | Section-pair assembly | The 52 rows group into 16 homogeneous sections, giving 256 ordered pairs and 12 width blocks. This covers the frozen integer coefficients, the common divisor 330·16·(√2)^(D mod 2)·√8072064, and the pair corrections −1/8 β, −1/8 v and +1/8 tr(B t) | **A** + **C**. Since 2026-12-19 the assembly arithmetic is **L**: the audit's rule over the 4,111 frozen rows, the 1,724 certified requests and the totals equal to the audit's, with `trial_local_margin` for the assembled double integrals ([record](FIXED52_TRIAL_LOCAL_MARGIN_LOCAL_REPLAY_2026_12_19.md)). The rule's derivation from the literal integrand stays **A** | Final audit §1 and §3 |
| O7 | Gaussian moment law | Every polynomial moment is determined by a recursion in K⁻¹; existence, uniqueness and square-root elimination | **L** | W2 steps 1–4 (`d90e726`, `0e50c8a`, `090513c`, `e90f67e`) |
| O8 | Moment evaluation | The 155 covariance moments of the audit, at Gram degree ≤ 11, expressed in K⁻¹ (or in the eigenvalues of K⁻¹) | **C** (determinant MGF, `33ad0c17`). Since 2026-12-19 also **L**: matrix moments in the power-sum basis are proved for every moment functional ([table](FIXED52_W2_MOMENT_TABLE_LOCAL_REPLAY_2026_12_19.md), 244 entries, checked by `decide +kernel`). The conversion to (s,u,v) is still open | Final audit §3; W2 steps 1–8 |
| O9 | Orientation integration | Integration over the uniform t = n·m ∈ [−1,1] by the substitution t/√Δ, giving 1,220 integrated requests | Degree-1 pieces **L** (`rationalOrientation`, trace assembly). The [inverse pair-matrix formulas](FIXED52_O9_PAIR_INVERSE_LOCAL_REPLAY_2026_12_19.md) are **L**. All 1,220 requests reproduced through the Lean-proved formulas: **C** ([chain check](FIXED52_O9_ORIENTATION_CHAIN_CHECK_2026_12_19.md)). The integration theorem `kind_integral` is **L** for every table triple and contraction kind ([sum](FIXED52_O9_ORIENTATION_SUM_LOCAL_REPLAY_2026_12_19.md), [bridge](FIXED52_O9_ORIENTATION_BRIDGE_LOCAL_REPLAY_2026_12_19.md)); evaluating it by kernel on the trial's requests is still open | OrientationMoment, Trace, TraceAssembly |
| O10 | Normalization | The π^{27/2} and b^{1/4} amplitudes cancel in the quotient, via `gaussianCommonScale` | **L** (partly) / **U** (applying it to the assembled integrals) | ScalarMargin |
| O11 | Final arithmetic | 25M − 66(A + H/16) > 0 for the exact rationals, and the transfer by common scale | **L** (`BFSSFixed52ScalarMargin`; `rational_margin` and `trial_local_margin`) | Scalar margin handoff |

**Under option B:**

- Only **O5** may remain a hypothesis.
- O1–O4, O6 and O8–O10 must be proved natively. Until they are, each one stays an explicitly named premise and is never folded into O5.
- A native margin theorem must take O5's statements as named hypotheses on the native cores. It must not assume anything about the integrals themselves.

## Custody gap (closed 2026-12-19)

O5, O6 and O8 all read the frozen reconstruction `reconstruction_13fit_2hold.json` (blob `aef623ab…`). That file lives in the owner-supplied November 28 supplemental archive: SHA-256 `049469a0b3fe72849708a001906412efdc8ed965958e4f2302804408eecf2608`, 2,479,093 bytes, 406 entries. Earlier today the archive was not on GitHub, and the pinned MGF audit failed with `FileNotFoundError`. The previous lead's checks are in [the recovered-archive receipt](fixed52_recovered_archive_replay_and_first_jet_receipt_2026_12_18.json).

**Closed.** The owner attached the archive. Its SHA-256, size, entry count and CRCs all match, and it holds the pinned reconstruction blob. It is now committed unchanged as [`BFSS_fixed52_complete_computational_certificate_2026-11-28.zip`](../original-archives/BFSS_fixed52_complete_computational_certificate_2026-11-28.zip) with a [custody receipt](../original-archives/BFSS_fixed52_complete_computational_certificate_2026-11-28.custody.json), in commit `14a997c`.

**Replay from GitHub alone.** The pinned MGF audit was rerun in a scratch copy, with the reconstruction extracted from the committed archive. It exits 0, with 12/12 width blocks and 3/3 totals exact and the strict margin true. Its JSON output is identical to the committed [`audit_mgf_integral.json`](local-exact/audit_mgf_integral.json). See the [replay receipt](fixed52_mgf_audit_archive_replay_receipt_2026_12_19.json). This is exact computation (**C**). It changes no Lean status: O8 is still **U** natively, and O5/O6 still need native statements.

## Corrections to earlier records

- The [scope record](FIXED52_NATIVE_MARGIN_SCOPE_2026_12_19.md) and the December 19 handoff described W2 as "2,254 coefficients". That figure was the MGF expansion size in the failed degree-10 attempt. The successful degree-11 audit uses 3,430 MGF terms, but the quantities that actually need computing are **155 covariance moments** and **1,220 integrated requests**. The compression comes from the invariant reduction to (s, u, v) and Cayley–Hamilton.
- The trace derivation's "seven contraction families" are the O5 objects. The pair corrections and the profile-derivative terms belong to O4 and O6, not O5.

## Open questions this ledger raises

1. **Can O4 be bypassed?** BT defines `literalH` directly from ‖Qₐψ‖². A direct pointwise expansion of ‖Qₐψ‖² would replace the integration by parts with more families, because cross terms ⟨T∂ψ, Bψ⟩ remain. That trades O4 for a larger O5. Which choice minimizes the unproved surface? Unresolved.
2. **What is the smallest moment object?** The audit diagonalizes K⁻¹: G = Λ^{1/2}G₀Λ^{1/2}, with G₀ a standard Wishart(9, I/2). That suggests one universal moment table for G₀, independent of orientation and widths, plus a scaling lemma. The [Wishart compression check](FIXED52_WISHART_COMPRESSION_EXPLORATION_2026_12_19.md) confirms a stronger version: a general-covariance Gram recursion needs no diagonalization at all.

**2026-12-20 update.** [BV GREEN](FIXED52_BV_LOCAL_MARGIN_GREEN_2026_12_20.md), run 50566577644, makes the following **Q** *for the local objects*: O6's assembly arithmetic, O8 (moments in the power-sum basis and the (s,u,v) conversion), O9 (`kind_integral` and the trial's 1,724 request integrals) and O11's `trial_local_margin`. They are not yet bound to the literal integrals: O1 (part 1 is **L**) and O2–O5 remain open.

**2026-12-19 (evening) update.** [Mass bridge](FIXED52_MASS_BRIDGE_LOCAL_REPLAY_2026_12_19.md) (**L**): for any cores, O5 mass (`rowPair = N · massPoly` on all 256 ordered section pairs, one common `N`) implies `∫‖ψ‖² = N · massLoc`; `gaussian_mass_bridge` states it for `originalGaussianTrial M v`. Open for O5 mass: check that the native `originalTrialCore` matches the engine's core vectors up to the explicit `√2`, `330` and parity factors.

**O5 mass check (C).** [Native-convention exact check](FIXED52_O5_MASS_NATIVE_CHECK_2026_12_19.md): at the diagonal fixtures (0,0,1), (2,3,4) and (1,3,5), the last two new points, all 256 native row-pair sums equal the frozen mass polynomials with **N = 1**; the negative controls fail. With O5 mass, `gaussian_mass_bridge` would give `literalMass = massLoc`. Off-diagonal extension (covariance plus polynomial identification) remains **A**.

**O4 unit weight (L).** [Charge IBP](FIXED52_O4_CHARGE_IBP_LOCAL_REPLAY_2026_12_19.md): `charge_ibp` proves `(1/16)Σ∫‖Qψ‖² = ∫(½|∇ψ|² + u|ψ|² + Re⟨ψ,Yψ⟩)` for Schwartz `ψ` and abstract data satisfying the four Clifford relations. Open: native binding of `Q` (O3), the relations for the native data, Schwartz regularity of the native trial, the weighted case, and the H-family expansion.

**O4 weighted (L).** [Weighted charge IBP](FIXED52_O4_CHARGE_IBP_WEIGHTED_LOCAL_REPLAY_2026_12_19.md): `charge_ibp_weighted` proves the audit's weighted identity, with both correction terms, for any temperate real weight (including `‖x‖²`). O4's analytic content is now **L** for abstract data. The native relations, the binding and regularity remain open.

**O3 native Clifford (L).** [Native charge identities](FIXED52_O3_NATIVE_CLIFFORD_LOCAL_REPLAY_2026_12_19.md): the native data satisfy the four relations for every `AlgebraData N`. `native_charge_ibp` and `native_charge_ibp_weighted` hold for the literal native kinetic plus potential charge and any Schwartz `ψ`, with `u = un` and `Z = Zn` defined from the native potential. Open: the `ordinaryChargeField` unfolding (CI), `un = invariantU` and `Zn = coreZ` for the paired data, regularity of the trial, and the H and aux expansions.

**O3 native u (L).** [`un_paired`](FIXED52_O3_NATIVE_POTENTIAL_U_LOCAL_REPLAY_2026_12_19.md): for `pairedAlgebraData`, the `u` defined by `Σ B†B = 16u` equals `invariantU ∘ trialCoordinates`. Open on the H side: `Zn = coreZ (originalTrialK)`.

**O3 native Zn (L).** [`Zn_paired`](FIXED52_O3_NATIVE_YUKAWA_ZN_LOCAL_REPLAY_2026_12_19.md): for `pairedAlgebraData`, the `Z` defined by the native divergence term equals `coreZ (originalTrialK) ∘ trialCoordinates` (operator equality). With `un_paired`, O3's coordinate correspondence is closed for both the potential and the Yukawa term. Still open: the `ordinaryChargeField`/`literal*` unfoldings (CI) and trial regularity.

**H potential part (L) and O5 y (C).** [Potential bridge](FIXED52_POTENTIAL_BRIDGE_LOCAL_REPLAY_2026_12_19.md): `native_potential_bridge` proves that O5 mass and O5 y, with one common `N`, give `∫ (un ‖ψ‖² + Re⟨ψ, (1/√2) Zn ψ⟩) = N · potLoc` for the native paired trial. The `u` term needs no new hypothesis (`uPair_eq`, kernel). The O5 y native check finds 256/256 pairs equal with `N = 1` at (0,0,1), (2,3,4) and (1,3,5). `HLoc_split` (**L**) proves `HLoc = potLoc + kinLoc`. Open for H: the kinetic bridge `∫ ½ Σ‖∂ψ‖² = N · kinLoc` (O2/O3 profile and core derivatives, with O5 τ and ν).

**H kinetic part and full H bridge (L); ν Euler trace (C).** [Kinetic and H bridge](FIXED52_KINETIC_AND_H_BRIDGE_LOCAL_REPLAY_2026_12_20.md): `kinetic_bridge` gives `∫ ½ Σ‖∂ψ‖² = N · kinLoc`, and `H_bridge` gives `∫ (½ Σ‖∂ψ‖² + u‖ψ‖² + ⟨ψ, Yψ⟩) = N · HLoc`, for differentiable row polynomials under O5 mass, y, τ and ν (symmetric part, derivative on the right section). The frozen ν records pass the exact Euler-trace test `tr ν = deg(r) · mass` at 256/256 pairs; the opposite orientation fails at 96. **O5 τ has no native or consistency check yet.** Open: native differentiability and Schwartz regularity of the paired trial, the corollary through `native_charge_ibp`, the aux list, and the CI gate.

**Native H bridge (L); native τ/ν check (C).** [Native H bridge](FIXED52_NATIVE_H_BRIDGE_LOCAL_REPLAY_2026_12_20.md): `native_H_bridge` proves that the right side of `native_charge_ibp` for the paired trial equals `N · HLoc`, under O5 mass, y, τ and ν. The native cores and rows are proved differentiable. The dual-jet check at (0,0,1) gives 256/256 for τ and 256/256 for sym ν, with `N = 1`; that point tests the u⁰v⁰ part only. Open for H: Schwartz regularity of `originalGaussianTrial`. Open for A: the aux list (t, β, v, B2, CV).

**Trial Schwartz regularity and native charge H (L).** [Memo](FIXED52_TRIAL_SCHWARTZ_AND_NATIVE_CHARGE_H_LOCAL_REPLAY_2026_12_20.md): `trialSchwartz` shows that the native trial is a Schwartz function, for any `AlgebraData 2` and seed. Then `native_charge_H` gives `(1/16) Σ_α ∫‖Q_α ψ‖² = N · HLoc` for the literal native charge of the paired trial, under O5 mass, y, τ and ν. Open: the A (aux) part, and the CI identification of BT's `literalMass` and `literalH` with these integrals.


**A split and s-weighted common part (L).** `BFSSFixed52ASplit.cAux_eq` (kernel) splits the audit's aux list into per-pair contributions, and `auxLoc_split` gives `auxLoc = commonS + corrLoc`. Here `commonS` is the s-shifted H contributions and `corrLoc` is the t, β and v corrections. `BFSSFixed52ACommon.commonS_bridge` proves `∫ s·(½Σ‖∂ψ‖² + u‖ψ‖² + ⟨ψ,Yψ⟩) = N · commonS` under the same O5 mass, y, τ and ν hypotheses as H. It needs no new hypothesis, because every aux key of a common calc is its H key with the s exponent raised by one (`SI_aux`). Receipts: `fixed52_aux_asplit_receipt_2026_12_20.json` and `fixed52_aux_acommon_receipt_2026_12_20.json`. Open on the A side: the native t, β and v corrections (O5 t, β, v) and their binding to `native_charge_ibp_weighted` with W = s.

**A corrections (L).** `BFSSFixed52CorrExpand.corr_expand` expands `Σ_d ⟪ψ, B_d ∂_d ψ⟫_ℝ` into ordered section pairs for any real-linear family `B_d(x)`. The pair terms are `tR` (derivative on the right profile) and `betaR` (derivative on the right polynomial). This step is pure algebra. `BFSSFixed52ACorr.corr_bridge` proves `∫ (−(1/16) Σ_d ⟪ψ, B_d ∂_d ψ⟫ − (1/(8√2)) ⟪ψ, CV ψ⟫) = N · corrLoc` from three explicit hypotheses, with one common `N`:
- O5 t: the symmetric part of `nuOf x tR` is `2N · rowsMat(t rows)`.
- O5 β: `betaR = 2N · rowsScal(β rows)`.
- O5 v: `rowPairY CV = √2 N · rowsScal(v rows)`.

The β and v rows have Gram power 0 (`corr_rows_p0`, kernel). Open: identifying `B_d` and `CV` with the native weighted correction terms of `native_charge_ibp_weighted` at `W = s`, and checking O5 t, β and v natively.

**s-weight identity and native operators (L); O5 β (C).** [Memo](FIXED52_A_SPLIT_CORRECTIONS_AND_BETA_CHECK_2026_12_20.md).
- `charge_ibp_s` merges the three weighted-IBP corrections at `W = ‖x‖²` into one integral `∫ corrS`.
- `BFSSFixed52NativeAOps` defines the native `Btn` and `CVn`.
- Native β check at (0,0,1): 256/256 pairs, 128 of them nonzero, with ratio exactly 2. This is the Lean O5 β with N = 1.

Open: the native assembly `native_charge_A`, where local elaboration hits slow definitional checks on the 2²⁴-dimensional fermion space; v and t at nondegenerate fixtures; β at further fixtures.

**native charge A and the conditional literal margin (L).** [Memo](FIXED52_NATIVE_CHARGE_A_AND_CONDITIONAL_MARGIN_LOCAL_REPLAY_2026_12_20.md).
- `native_charge_A`: `(1/16)Σ_α∫‖x‖²‖Q_αψ‖² = N·auxLoc` under the seven O5 identities.
- `literal_margin`: BT's literal bodies, with one common `N` and `0 < litMass`, give `66(litA + litH/16) < 25·litMass`. `N = 1` is not needed.

Open for the integrated gate: the definitional identification `literal* = lit*` at the seed, and `literalMass_pos`. Open mathematically: the O5 identities themselves (**H**). Native fixture checks are evidence only.

**O5 v and t at (1,3,5) (C).** The native check (`o5_vt_native_check.py`) ran as four sequential shards. Each shard has a receipt and a pickle digest, and the combine step asserts complete, nonduplicated coverage of all 12 B keys. Results over 256 pairs:
- v agrees on all 256 pairs, 128 of them nonzero, with ratio exactly 1. This matches the Lean O5 v (`rowPairY CVn = √2·N·rowsScal`) with N = 1.
- t agrees on all 256 pairs, both the symmetric part (the Lean O5 t) and the full matrix. 108 pairs have a nonzero diagonal.
- There are 0 parity violations.

This is fixture evidence for the universal O5 identities, not a proof. Output: `out_vt_135.json`; receipts: `vt_shards_135/`.

**BT boundary reached (L, against the restored BU closure).** `BFSSFixed52LiteralBoundary` proves three things:
- BT's `literalMass`, `literalH` and `literalA` equal the literal bodies at `originalFixed52Seed`, by unfolding `ordinaryChargeField`.
- `fixed52_conditional_quarter_energy`: the seven O5 identities at the seed, with one common `N`, give BT's `‖normalizedWeightedOutput (1/4)‖²/16 < 25/66`.

Sole remaining premises: the O5 identities (**H**). Remaining step: CI qualification of this local assembly. See the [BW scope](FIXED52_BW_INTEGRATED_GATE_SCOPE_2026_12_20.md).

**O5 v and t at (2,3,4) (C).** The run used four sequential shards with receipts, and coverage was complete and nonduplicated. v matches on 256/256 pairs (128 nonzero, ratio 1). t matches on 256/256 pairs, both symmetric and full. There are 0 parity violations.

v and t now agree at both nondegenerate fixtures, (1,3,5) and (2,3,4), with N = 1. Together with mass and y at three fixtures, and τ, ν and β at (0,0,1), every O5 family has native fixture agreement. This is evidence, not proof, of the universal identities.

**BW candidate and conditional existence (L, 2026-12-20).** `fixed52_conditional_nonzero_kernel` composes `literal_margin_seed` with BU's qualified `quarter_margin_nonzero_kernel`. Under exactly the seven O5 identities, with one common `N`, it gives `∃ k, H₀ k = 0 ∧ (k : P₀) ≠ 0`.

The [BW contract](FIXED52_BW_INTEGRATED_CONTRACT_2026_12_20.md) qualifier passes all four modes locally on 115 modules, with 300 standard-axiom roots ([receipt](fixed52_bw_local_full_replay_receipt_2026_12_20.json)). CI dispatch is pending.

**O5 route assessment.** See the [feasibility memo](FIXED52_O5_MASS_CERTIFICATE_FEASIBILITY_2026_12_20.md).
- Mass reduces to the 78 entries of the 12×12 core Gram.
- Covariance (BK, AL), polynomial support and the full-rank designs reduce every family to 13 fit-fixture evaluations.
- Kernel-checked evaluation on the full carrier is infeasible as measured.
- Fixture runs that discharge no obligation are dropped.

**BW GREEN (Q, 2026-12-21).** Run 50716249847 at `bd69da1b6` qualifies `fixed52_conditional_nonzero_kernel` ([record](FIXED52_BW_INTEGRATED_GREEN_2026_12_21.md)). The only remaining obligations for unconditional existence at this seed are the seven O5 identities (H).

**O5 (A+C, 2026-12-21).** All seven identities (mass, y, v, t, τ, ν, β) hold with N = 1 at `originalFixed52Seed`. The evidence is exact computation with rigorous bounds, plus the Dec 18 class and rank argument ([record](FIXED52_O5_ALL_SEVEN_EXACT_DISCHARGE_AND_EXISTENCE_2026_12_21.md)).

The existence milestone therefore holds at the A+C level. The only remaining step to Q is a native Lean proof of the seven identities, which is not yet done.


**Route (b) progress (C, 2026-12-21).** The mass family's core Gram is computed entirely in the Spin(6)-singlet Howe model, from the bound seed singlet, and matches the native values at 001, 135 and 234 ([record](FIXED52_O5_MODEL_MASS_GRAM_2026_12_21.md)). This changes no obligation status: O5 stays at A+C, and native Lean qualification remains open.
