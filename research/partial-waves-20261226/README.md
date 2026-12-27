# The spaces `W_m` ("even partial waves")

Started 2026-12-26, after [RIS1](../invariant-spectrum-20261225/RIS1_GREEN_2026_12_26.md). **Proved in Lean locally (L), read once, not qualified.** `W_m` is defined by linear relations; for `m ≥ 1` it is not a full rotation sector.

1. [Result](RESULT_2026_12_26.md): statements and limits.
2. [Review by Grok](REVIEW_GROK_2026_12_26.md) and [disposition](REVIEW_DISPOSITION_2026_12_26.md).
3. [Contract EPW1](EPW1_CONTRACT_2026_12_26.md), approved, [**run GREEN**](EPW1_RUN_2026_12_26.md), not yet qualified; [qualifier](qualify_epw1.py), [rehearsal receipt](epw1_local_receipt.json). [Reading of two files](REVIEW_DEFINITIONS_GROK_2026_12_26.md): pass with one remark, [settled](REVIEW_DISPOSITION_DEFINITIONS_2026_12_26.md). **Open:** the owner's approval of a reading after the run.
4. [Obligation and proof](PROOF_OBLIGATION.md).
5. [Lean modules](lean/) with [receipt](lean/LOCAL_RECEIPT_2026_12_26.json); [`WeightSlice`](supplement/WeightSlice.lean) and [`WaveStatements`](gate/WaveStatements.lean) with [receipt](supplement/LOCAL_RECEIPT_SUPPLEMENT_2026_12_26.json).
6. [Exact check](checks/averaging.py) of the averaging constant (C).
