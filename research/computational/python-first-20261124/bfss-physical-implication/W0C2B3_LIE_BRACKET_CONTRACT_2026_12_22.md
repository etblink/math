# W0C2B3 candidate contract and W0C2B2 audit: original skew-K Lie bracket (2026-12-22)

Project Lead record, prepared at the owner's request of 2026-12-22 09:03 ("investigate whether the new generator
commutator proof derived from LB1C1 resolves the original W0C2B2 obligation in its entirety. If appropriate, prepare it
for separate qualification as a reusable mathematical result"). **Status: prepared, not dispatched.** Nothing here is
qualified until a run is verified.

## 1. Audit: does the bracket proof resolve W0C2B2 in its entirety?

**Yes, and it also gives the later W0C2B3 target directly** (A, with the local L check in §4). The comparison uses the
frozen W0C2B2 R1 pre-gate (2026-11-18) and the R1/R2 sources.

| Frozen obligation | Statement (original `Fermion 2`, `Source48Label`, actual `sourceNormalizedGamma`, `originalSource48BivectorK`) | Resolved by |
| --- | --- | --- |
| W0C2B2 root 1 | `[K(A), Γ_k] = Σ_p (complexify A)_{pk} • Γ_p`, `Aᵀ = −A` | the R2 composition of LB1C1 and W0C2B0N, unchanged (it compiled in R1 and R2; only root 3 failed) |
| W0C2B2 root 2 | `[[K(A),K(B)], Γ_k] = Σ_q ((cA)(cB) − (cB)(cA))_{qk} • Γ_q`, `Aᵀ = −A`, `Bᵀ = −B` | W0C2B1 R2's `originalFock_commutator_covariance_bracket`, unchanged |
| W0C2B2 root 3 | `D(A,B) Γ_k − Γ_k D(A,B) = 0`, `D` = W0C2A's exact `originalSource48K_lieDefect` | `D(A,B) = 0`, then `zero_mul`, `mul_zero`, `sub_zero` (no commutator expansion) |
| W0C2B2 root 4 | `∀ k, Commute (D(A,B)) Γ_k` | from root 3 by `sub_eq_zero.mp` |
| W0C2B3 (prospective, never staged) | `[K(A),K(B)] = K(AB − BA)` via W0C2A's conditional theorem | **proved directly**: `originalSource48K_lieBracket`, with only `A` skew |

Differences from the frozen plan, stated exactly:

- **Route.** The frozen plan was centrality (roots 3–4) ⇒ W0C2A's trace and zero-kernel argument ⇒ bracket. The new proof
  goes the other way: the Leibniz rule `[K, γ_r γ_s] = [K, γ_r] γ_s + γ_r [K, γ_s]` with LB1C1's covariance gives the bracket
  outright (`FCP.NativeBracket.bivectorK_bracket`, proved once for an arbitrary finite index type and ring, scalars
  through a central function `ψ`). Centrality is then a corollary. W0C2A's trace, CT0 and W0C1's zero-kernel theorem are
  not used for the bracket; `lieBracket_via_W0C2A` checks that W0C2A's conditional theorem, fed root 4, gives the same
  identity.
- **Hypotheses.** The bracket needs only `Aᵀ = −A`; `B` is arbitrary. Roots 2–4 keep `hB` to match the frozen statements
  (root 3 does not use it).
- **Names.** The roots are restated in a new namespace `FCP.W0C2LieBracket` with the frozen names and statements; the
  historical W0C2B2 sources and their RED evidence are unchanged.
- **Why the historical third root failed.** R1: kernel timeout in an expanded `abel`; R2: maximum recursion depth applying
  a private commutator-subtraction lemma to the actual defect. The new root 3 never unfolds the defect's commutator; it
  rewrites the defect to `0`. The related elaboration hazard (instance unification unfolding the Majoranas) is recorded
  in the uniqueness record §2.1 and avoided by keeping operator data abstract in `op_bracket`.

Scope: this is an algebraic identity for the original bivector operators. It does not establish a Spin(9) or SO(48)
representation on the physical gauge-restricted Hilbert space, ground-state existence, a spectral gap, or any physical
claim.

## 2. Target modules

| Module | Role | Key roots |
| --- | --- | --- |
| `native_uniqueness/NativeBracket.lean` | generic and original bracket | `Kf_bracket`, `bivectorK_bracket` |
| `native_uniqueness/W0C2LieBracket.lean` | W0C2B3 statement, defect zero, four W0C2B2 roots, W0C2A consistency | `originalSource48K_lieBracket`, `originalSource48K_lieDefect_eq_zero`, roots 1–4, `lieBracket_via_W0C2A` |
| `native_uniqueness/W0C2LieBracketConsumer.lean` | independent importing consumer, source-true control (`A = 0`) | `bracket`, `defect_zero`, `defect_central`, `control_zero` |

`NativeBracket` is the same file the FIXED52-BY chain uses, pinned to the same blob in both qualifiers.

## 3. Gate

- **Qualifier** [`local-exact/qualify_w0c2b3_lie_bracket.py`](local-exact/qualify_w0c2b3_lie_bracket.py): `preflight`
  (blob pins of the three modules and the four donors LB1C1 `c2e7a7c6…`, W0C2B0N `c5841055…`, W0C2A `51c4b4ab…`,
  W0C2B1 R2 `861628fe…`, the same blobs the frozen W0C2B2 pre-gate named; forbidden-token scan; imports limited to the
  donors, Mathlib and earlier modules) → `BFSS_W0C2B3_PREFLIGHT_PASS`; `oai` (lake-builds the four donors from source)
  → `BFSS_W0C2B3_OAI_PASS`; `build` (strict compile, stock `leanchecker` replay, standard axioms only, key roots,
  `lean/` unchanged) → `BFSS_W0C2B3_BUILD_PASS`.
- **Workflow** [`.github/workflows/bfss-w0c2b3-lie-bracket-strict.yml`](../../../../.github/workflows/bfss-w0c2b3-lie-bracket-strict.yml):
  one job, dispatch-only, main-only, `candidate_sha == GITHUB_SHA`, workflow identity, Lean 4.34.1, Mathlib `d13f23b7`,
  `contents: read`; three `MODULE … PASS` lines; sentinel `BFSS_W0C2B3_LIE_BRACKET_STRICT_PASS`. No artifacts are consumed.
- Independent of FIXED52-BY and of O5; either can be dispatched first.

## 4. Local evidence (L)

2026-12-22: all three modes passed locally with the exact qualifier (`lake build` of the four donors, about 25 minutes on
two cores the first time; then compile and replay 26 s, 24 s, 28 s). Every root: `propext`, `Classical.choice`,
`Quot.sound`.

## 5. What a GREEN would change

W0C2B2 and W0C2B3 move from BLOCKED / PROSPECTIVE to qualified through this gate; the historical W0C2B2 R1/R2 REDs remain
the record of that architecture's failure. The bracket becomes a reusable qualified lemma: for any vector annihilated by
`K(A)` and `K(B)` with `A` skew, `K(AB − BA)` annihilates it too (`bivectorK_bracket_annihilates`).
