# Exact native certificate: generators

Regeneration (2026-12-22), from this directory's parent:

1. `GENSET=all python3 native_system.py OUT` → `OUT/native_system.pkl` (all 36 planes and 3 colours; ~9 min).
2. `python3 exact/gen_exact_cert.py exact_cert.json` (reads `/tmp/natall/native_system.pkl`; exact union-by-size over Q(i)
   without colour 0; rows recomputed from Lean's term lists; ~12 min). SHA-256 of the JSON is in the receipt.
3. `python3 exact/gen_inz_tables.py exact_cert.json inz_tables.json` → tables for `NativeInZData.lean`.
4. `python3 exact/emit_lean.py OUTDIR` → `NativeCertData.lean`, `NativeTermData.lean` (flips recomputed in Lean's group order).
5. `python3 exact/emit_hints.py OUTDIR` → `NativeHintData.lean`.
6. `python3 gen_exact_segments.py OUTDIR` → `ExactSeg*.lean`, `ExactLine.lean`; `./run_exact_all.sh OUTDIR LOG 6`.

`lean_model.py` is an independent Python model of Lean's packed generator actions, read from the Lean definitions; it
reproduced every certificate row up to a constant per generator. `torus_check.py` verifies the torus weights are linear,
colour-blind and pattern-determined. `elim_subset.py` and `elim_exact_sizes.py` are the measurements that colour 0 is
not needed and that exact ratios have height at most 26 and denominators dividing 6.
Scripts contain absolute `/tmp/...` paths from the 2026-12-22 run; adjust when regenerating.
