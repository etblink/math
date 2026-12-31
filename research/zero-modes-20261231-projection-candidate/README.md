# FIXED52 kernel projection candidates

December 31, 2026 Pacific. Project Lead. **Uncompiled Lean candidates (H), with supporting analysis (A) and exact scalar computations (C).** No change to the existence theorem, the recovery branch, or qualification status.

The [earlier analytical proof](../zero-modes-20261223/FIXED52_OVERLAP_AND_RESOLVENT_2026_12_31.md) shows why the existential norm floor alone is insufficient. The canonical kernel projection is the orthogonal component of the closure of the Hamiltonian range. These files expose the information already constructed in the RD0 proof and compose it with the actual weighted graph. No new source contractions.

## Proposed roots

All three final statements use the literal normalized native input ψ and original paired physical Hamiltonian H₀. Each is meant to have no hypotheses.

```text
∃ k : H₀.domain,
  H₀ k = 0 ∧
  ψ - k ∈ closure(ran H₀) ∧
  b < ‖k‖²
```

| Candidate theorem | b | Required donors |
| --- | --- | --- |
| `Fixed52ProjectionTrial.quarter_projection` | 1/225 | Existing Fixed52End closure |
| `Fixed52ProjectionSharp.sharp_projection` | 2773/20000 | Also local SharpHardy at 23/10 |
| `Fixed52ProjectionRefined.refined_projection` | 1397/10000 | Also the refined absorption at 5743/2500 |

The actual notation uses the physical coercions and `H₀.toFun.range.topologicalClosure`. The residual condition is essential. For a self-adjoint H, `(closure(ran H))⊥ = ker H`: a vector orthogonal to ran H belongs to the adjoint domain with adjoint output zero, and symmetry supplies the converse inclusion. Thus the three roots specify the same unique underlying vector k = Pψ. The norm floors are intrinsically scaled.

## What changed

- [ProjectionCore](lean/ProjectionCore.lean) retains the original orthogonal decomposition in RD0. The decisive new step rewrites ψ−k as the range component r before exporting the existential result. The abstract RD1A projection adapter is reused with this conclusion.
- [ProjectionAdapter](lean/ProjectionAdapter.lean) calls the existing `original_weighted_range_pairing`. It then uses the physical Haar projection properties from 68E. The column constant remains a parameter.
- [ProjectionRatios](lean/ProjectionRatios.lean) applies the same seven local O5 roots as Fixed52End, with N = 1. The three integrals use the common Gaussian scale. Its quotient identity holds for every positive regulator. The scalar inequalities use rational decisions.
- [ProjectionTrial](lean/ProjectionTrial.lean) binds the earlier regulated bound at ε = 1/4. All three external import leaves of the four quarter candidate files are in the [pinned author recovery table](https://github.com/etblink/math/blob/117be56c95b2fd33717315295bd58e8445f167de/research/fixed52-source-first-20261231/data/closure.tsv). No extra donor import is required here.
- [ProjectionSharp](lean/ProjectionSharp.lean) uses the unchanged earlier local column bound and ε = 1/64. No regulator limit is needed.
- [ProjectionRefinedHardy](lean/ProjectionRefinedHardy.lean) and [ProjectionRefined](lean/ProjectionRefined.lean) implement the analytical refinement. The existing last scalar absorption accepts the simple upper bound 102997/100000 for cap2. Then (2·183777/250000 ÷ (97003/100000))² < 5743/2500. The other algebraic and angular steps are unchanged.

The candidate is intentionally split at the abstract argument, concrete adapter, and scalar quotient. This leaves existing theorem files alone and avoids redoing any finite source evaluation.

## Critical controls

1. If the residual condition is omitted, H = diag(0,1), ψ = e₂ and k = 2e₁ meet a positive norm floor greater than 1 with zero overlap. With the condition, only k = 0 is permitted.
2. Replacing the closed range by the exact range is false in general. On ℂ⊕ℓ²(N), let H be zero on the first summand and multiplication by 1/n on the sequence. Choose the tail of ψ proportional to (1/n). Its projection residual belongs to the closed range but has no ℓ² preimage. This is why a gap or a bounded inverse at zero is unnecessary.
3. Self-adjointness is substantive. For H = [[0,1],[0,0]] and ψ = e₂, the range pairing vanishes, but the kernel and the range are both spanned by e₁.
4. The current source recovery may not have compiled SharpHardy. Keep the first four files separate. No donor replay is repeated for this draft.

[Exact scalar and source checks](check_projection_candidate.py) with [actual output](scalar_check.json) verify 15 directly inspected donor blob IDs, the three rational floors, the refined absorption, and import leaves. They are independent of Lean elaboration. The new rational cap upper bound is sharp enough that raising it by 1/100000 loses the target constant. This checks the scalar argument, not the mathematical validity of the underlying O5 premises.

## Reproduce the checks

From the repository root:

```sh
python -I research/zero-modes-20261223/check_bw_margin.py
python -I research/zero-modes-20261223/check_fixed52_overlap.py
python -I research/zero-modes-20261231-projection-candidate/check_projection_candidate.py
# Optional argument: the recovery checkout's data/closure.tsv
```

After the author's source-first replay, a separate build can use its object directory as a donor for *exploratory* binding. A replay from independent source objects is still needed for independent proof evidence. Use the pinned Lean binary and Mathlib/dependency paths as in the recovery driver. With those donor paths set in LEAN_PATH and the appropriate Lean bin directory on PATH, from the repository root:

```sh
set -eu
src="$PWD/research/zero-modes-20261231-projection-candidate/lean"
obj=$(mktemp -d)
export LEAN_PATH="$obj:$LEAN_PATH"
for m in ProjectionCore ProjectionAdapter ProjectionRatios ProjectionTrial; do
  lean -R "$src" -DElab.async=false -DautoImplicit=false -DwarningAsError=true -o "$obj/$m.olean" "$src/$m.lean"
  leanchecker -v "$m"
done
```

The sharper consumers need their own donor paths with the local SharpHardy closure. Then use the same commands for ProjectionSharp, ProjectionRefinedHardy and ProjectionRefined in that order. No compile occurred in my environment because the Lean toolchain and full donors were absent. In particular, elaboration, linter issues, kernel replay and printed axiom sets of the new files remain unchecked. The scripts neither fabricate checker evidence nor schedule CI.

## Further analytical consequence: stability against a different trial

Use the previous p = ‖Pψ‖² > 1397/10000 (A, with local proof inputs). For any other unit vector φ **in the same physical Hilbert space for the same H**, put u = |⟨ψ,φ⟩|. If ψ and φ have distance at most δ, then u ≥ 1−δ²/2. Define κ = Pψ/√p, a unit kernel vector. By decomposing φ along ψ and using Cauchy–Schwarz on the remainder,

    ‖Pφ‖ ≥ |⟨κ,φ⟩| ≥ max(0, u√p − √((1−u²)(1−p))).

The right side before the max is increasing in both u and p on [0,1]. For δ ≤ 1/4, use u ≥ 31/32 and the rational enclosures √p > 37376/100000, √(1−p) < 92753/100000 and √(1−u²) < 24804/100000. The exact arithmetic proves ‖Pφ‖² > 87/5000 (1.74%). Positive overlap is guaranteed even at δ = 0.38, because δ²−δ⁴/4 < 1397/10000. This latter criterion is optimal from p and unit-vector distance alone, in a two-dimensional space with a one-dimensional kernel and a closest unit vector in the orthogonal complement.

The result permits quantified error when comparing a numerical or alternative probe to the exact trial. It does not transfer a zero mode to a different discretized Hamiltonian or a different physical Hilbert space. The source-first existence checkpoint remains L.
