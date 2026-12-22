# Upstream tensor geometry transfer review — 2026-12-22

## Status
Independent Grok report supplied by owner; reviewed by ChatGPT. No new qualified mathematics or upstream proof replay. Grok pins openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 and etblink/math@215a2754ebcaed106dee2b7e6fd3a2e9ed28bdd1. Source references and theorem descriptions below are reported, not independently checked.

## Reported findings
Euclidean geometry in the asymptotic spectrum of tensors (Nov 24): thm:main, thm:flatlaw, thm:flats, thm:hilbert concern asymptotic restriction prices, shared-label mean width and spectral points. lean/docs/379.md reportedly excludes infinite-dimensional extension from formalization. Arithmetic tensor geometry (Dec 11 directory): thm:geometric-cost, cor:no-saving and modular:thm:modular-hyper concern tensor-power approximation, weighted wire lengths and arithmetic obstructions; lean/docs/382.md reportedly does not cover general tensor bounds. Relevant declarations reported: SpectralPlacementPrices.flatDiagonalLaw_chart, meanWidth_triangle, meanWidth_pair, DiagonalPriceLawsOn, exists_book_prices_of_flat. No demonstrated reduction from these cost models to FIXED52 finite exact contraction or Lean verification cost. Distinguish geometric wiring, arithmetic circuits, and kernel evaluation. Narrow negative transfer result is useful; no general impossibility theorem follows.

## Corrections and limitations
1. Grok uses BU endpoint 66(A+H/16)<25M; subsequent BX qualified implication uses 66A<25M. Antecedent remains unqualified. BX run 50978201610 reported by Claude; receipt hash cross-check outstanding.
2. Grok's assertion that restriction-monotone spectral prices are unchanged by coefficient replacement is too broad. Matrices [[1,1],[1,1]] and [[1,1],[1,2]] have identical support and different ranks (1 and 2). Rank is a restriction-monotone spectral point for bipartite tensors. Support-only invariants cannot distinguish these, but spectral invariants need not be support-only. This does not establish a useful FIXED52 spectral method. Ask for precise invariant and hypotheses before any no-transfer claim.
3. Absence of a reduction in reviewed material does not establish intrinsic complexity or rule out structural simplifications. No upstream Lean recompilation reported.

## Decision
Do not expand O5 or distract Claude's native uniqueness qualification. Preserve narrow negative result. Next independent inquiry: identify whether any coefficient-sensitive spectral invariant yields a useful finite statement for a concrete FIXED52 contraction, or explain the missing hypotheses. If none, close this transfer track and prioritize exotic four-sphere/topology upstream review. Keep monograph and visual explainer work separate.
