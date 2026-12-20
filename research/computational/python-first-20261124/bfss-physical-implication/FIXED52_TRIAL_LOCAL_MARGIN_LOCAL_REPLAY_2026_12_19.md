# FIXED52 — the assembled local margin, in Lean (local Lean replay)

December 19, 2026 Pacific. Project Lead record. Evidence type: **local Lean replay**, with kernel decisions. It is not CI-qualified. This record states precisely what is and is not proved.

## Proved

[`BFSSFixed52TrialMargin`](local-exact/BFSSFixed52TrialMargin.lean) proves the following.

- **`massLoc_eq`, `HLoc_eq`, `auxLoc_eq`.** Each assembled quantity equals `gaussianCommonScale (29/20)` times an exact rational: Mq, Hq or Aq. These are the exact totals of the pinned audit (`audit_mgf_integral.json`).
- **`rational_margin`.** 66(Aq + Hq/16) < 25·Mq.
- **`trial_local_margin`.** 66(auxLoc + HLoc/16) < 25·massLoc.

**What `massLoc`, `HLoc` and `auxLoc` are.** They are not numbers fed in. They are defined, in [`BFSSFixed52TrialContribs`](local-exact/BFSSFixed52TrialContribs.lean), as finite sums of real double integrals

c · ∫_{S²×S²} κ[(∫_x (G(x)ᵖ)_ae s^i u^l v^n e^{−xᵀK(z)x} dx)_{a,e}] d(law×law),

over the 21,028 contributions. The [audit assembly rule](local-exact/BFSSFixed52TrialAssembly.lean) produces these contributions from the [4,111 frozen rows](local-exact/BFSSFixed52TrialRows.lean).

**The proof chain, all in Lean:**

- [moment law, existence and uniqueness](FIXED52_W2_MOMENT_UNIQUENESS_LOCAL_REPLAY_2026_12_19.md);
- [Gram recursion](FIXED52_W2_GRAM_RECURSION_LOCAL_REPLAY_2026_12_19.md), [Stein–Haff identity](FIXED52_W2_HAFF_IDENTITY_LOCAL_REPLAY_2026_12_19.md), [power-sum relations](FIXED52_W2_HAFF_POWER_SUM_LOCAL_REPLAY_2026_12_19.md) and the [kernel-checked moment table](FIXED52_W2_MOMENT_TABLE_LOCAL_REPLAY_2026_12_19.md);
- [Gram invariants](FIXED52_GRAM_INVARIANTS_LOCAL_REPLAY_2026_12_19.md);
- [pair-inverse formulas](FIXED52_O9_PAIR_INVERSE_LOCAL_REPLAY_2026_12_19.md), [orientation sums](FIXED52_O9_ORIENTATION_SUM_LOCAL_REPLAY_2026_12_19.md) and the [bridge](FIXED52_O9_ORIENTATION_BRIDGE_LOCAL_REPLAY_2026_12_19.md);
- [request integrals](FIXED52_REQUEST_INTEGRAL_LOCAL_REPLAY_2026_12_19.md) and the [1,724 certified requests](FIXED52_TRIAL_REQUESTS_LOCAL_REPLAY_2026_12_19.md);
- the [assembly layer](FIXED52_ASSEMBLY_LAYER_LOCAL_REPLAY_2026_12_19.md), with 23 slice modules (`BFSSFixed52TrialSums00`–`22`), each decided by `decide +kernel` with index hints.

No square root, diagonalization, trusted table or native code is involved. Every root depends only on `propext`, `Classical.choice` and `Quot.sound`. [Receipt](fixed52_trial_margin_receipt_2026_12_19.json) · [logs](fixed52_trial_margin_logs_2026_12_19/).

## Not proved

This theorem says nothing yet about BT's `literalMass`, `literalH` and `literalA`. Identifying the assembled integrals with them is obligations **O1–O5** of the [ledger](FIXED52_SOURCE_TO_INTEGRAL_OBLIGATION_LEDGER_2026_12_19.md):

- **O1**, the native coordinates and measure;
- **O2**, the trial expansion;
- **O3**, the charge action;
- **O4**, the weighted integration by parts;
- **O5**, the seven literal family identities, which are the only permitted hypotheses.

The assembly rule is a faithful transcription of the audit's `calc`. That the audit's rule is the correct reading of those identities is itself part of the O4–O6 derivation (**A** + **C**), not of this theorem. Nothing here bears on physical validity.

## Resource notes (negative knowledge)

- A plain key search was killed at 15 GB for 1,000-contribution slices. Index hints (one key comparison each, soundness unaffected) brought a slice to about 35–150 s.
- One slice needed `maxHeartbeats 1000000` for elaboration.
- The environment restarted twice during the builds; every module was replayed from its recorded source blob.
