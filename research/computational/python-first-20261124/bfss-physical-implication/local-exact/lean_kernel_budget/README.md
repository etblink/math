# Lean kernel budget benchmarks (2026-12-21)

These are local measurements for [the feasibility memo](../../FIXED52_NATIVE_O5_LEAN_FEASIBILITY_2026_12_21.md) §2. Lean 4.34.1, checked with `decide +kernel`; no `native_decide`, no Mathlib. They are not qualification evidence.

- `pdot2000.lean`, `pdot8000.lean`: element-wise dot product over packed 64-bit words with linear decoding (1.6 s and 17 s).
- `tdot8192.lean`: divide-and-conquer decoding (17 s; the 32,768-term version took 247 s).
- `gen_benchmarks.py OUTDIR`: regenerates the 32,768-term Kronecker benchmarks (single literal: 347 s, of which all 347 s is literal parsing; chunked literals: 113 s). They are omitted here because they are several MB.

Run with `~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean FILE`, one at a time.
