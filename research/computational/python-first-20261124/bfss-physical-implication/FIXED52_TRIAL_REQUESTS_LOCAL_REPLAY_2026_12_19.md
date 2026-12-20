# FIXED52 — all 1,724 trial requests certified (local Lean replay)

December 19, 2026 Pacific. Project Lead record. Evidence type: **local Lean replay**, with kernel decisions. It is not CI-qualified.

[`BFSSFixed52RequestValues`](local-exact/BFSSFixed52RequestValues.lean) proves `trial_requests`. Every contraction request of the FIXED52 trial, ((a, b, c), p, (i, l, n), κ, v), satisfies

∫ conM κ z (gaussMat a b c p (i,l,n) z) d(law × law) = `gaussianCommonScale b` · v.

That is the double Gaussian–orientation integral of (Gᵖ)_ae · s^i u^l v^n, contracted by κ, with the exact rational v. The 1,724 requests come from the pinned audit's 1,220 `moment()` calls. Their values are certified in 33 chunk modules (`BFSSFixed52RequestValues00`–`32`), each by `decide +kernel` through [`reqOK_sound`](local-exact/BFSSFixed52RequestCert.lean). There is no native code, and the Python values are not trusted.

[`BFSSFixed52TrialContribs`](local-exact/BFSSFixed52TrialContribs.lean) proves `contribs_some`: the assembly rule finds every frozen record. It defines the assembled integrals `massLoc`, `HLoc` and `auxLoc` (Σ c · Jint over the rule's contributions) and proves the slicing lemma `assembled_split`.

Every root depends only on `propext`, `Classical.choice` and `Quot.sound`, and every module passed strict elaboration and `leanchecker` replay. Receipts: [part 1](fixed52_request_values_receipt_part1_2026_12_19.json) (chunks 00–14) · [part 2](fixed52_request_values_receipt_part2_2026_12_19.json) (chunks 15–32, combination, contributions).

**Resource history (negative knowledge).**

1. One module holding all chunks was killed at 15 GB.
2. A 100-request chunk over the late high-degree requests was also killed.
3. The generator therefore uses chunks of 100 up to request 1,200 and chunks of 25 after it. The heaviest replay (chunk 08) peaked near 8 GB.
4. The cloud environment restarted once, after chunk 14. The build resumed from chunk 15; nothing was rebuilt or assumed.

**Next.** Certify `ratSum` for the 21,028 contributions slice by slice, then prove massLoc, HLoc and auxLoc as the common scale times rationals equal to the audit's totals. Last, the margin 66(auxLoc + HLoc/16) < 25·massLoc.
