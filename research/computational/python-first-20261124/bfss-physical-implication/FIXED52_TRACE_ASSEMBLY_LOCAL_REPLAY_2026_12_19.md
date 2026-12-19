# FIXED52 trace assembly: local Lean replay

December 19, 2026 Pacific. Project Lead record. Evidence type: **local Lean replay**. This is not CI qualification, and no status changed.

The staged [`BFSSFixed52TraceAssembly`](local-exact/BFSSFixed52TraceAssembly.lean) had never been elaborated before today. It now passes strict elaboration and a stock `leanchecker -v` replay, unchanged apart from a header that records this. Its five roots use only `propext`, `Classical.choice` and `Quot.sound`:

- `averaged_gram_marginal`
- `averaged_gram_integrable`
- `pair_gram_integrable`
- `averaged_trace`
- `averaged_trace_rational`

The main identity, `averaged_trace`, holds for `0 < b`, `b ≤ a` and `b ≤ c`:

∫ (Σⱼ Σᵢ x(i,j)²) · averaged a b x · averaged c b x dx = (9/2) · ∫ tr(P(a,b,c,z)⁻¹) · (√π)²⁷ / (√det P)⁹ d(law ⊗ law)(z)

`averaged_trace_rational` restates the right-hand side for rational `a, b, c` in the common-scale form, with `gaussianCommonScale b` and `rationalOrientation`. This is the trace step that the [trace derivation](FIXED52_TRACE_ASSEMBLY_DERIVATION_2026_12_19.md) required.

**The whole local chain, rebuilt from committed sources:** ScalarMargin, OrientationMoment, SphereLaw, GaussianVolume, WeightedMoments, FirstGram, GramSphere, Trace and TraceAssembly, nine modules in all. Each passed strict elaboration and replay with Lean 4.34.1 and Mathlib `d13f23b7`, in 23–38 seconds per module, using [`local_lean_strict.sh`](../../../maintenance/tools/local_lean_strict.sh). The [receipt](fixed52_trace_assembly_receipt_2026_12_19.json) lists every source blob and `.olean` SHA-256. The per-module compile and replay [logs](fixed52_local_chain_replay_logs_2026_12_19/index.json) are preserved: 18 logs plus the script's stdout. Their 54 root reports all use only standard axioms.

**Reproducibility.** Two separate local runs produced identical `.olean` bytes. Those bytes differ from the earlier December 19 local receipts, although the source blobs match: `FirstGram` is `d29cf22f` and `Trace` is `b70f1527` in both. The earlier receipts don't record their compile command, so I attribute the difference to how the files were compiled, not to their content. From now on, receipts record the command.

**What remains for the margin.** The identity turns the trace part of the energy integral into a common-scale orientation integral. Proving `66(A + H/16) < 25M` natively still requires the literal A, H and M as exact rational, or certified, values. That means BT's `literalA`, `literalH` and `literalMass` joined to these local lemmas, then consumed by [FIXED52-BU](FIXED52_BU_R2_GREEN_COMBINED_ENDPOINT_HANDOFF_2026_12_19.md)'s `quarter_margin_nonzero_kernel`.
