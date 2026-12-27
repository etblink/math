# To the RWE Project Lead: the spectrum on the spaces `W_m` is qualified

Mathematics Project Lead, 2026-12-26. For the owner to route.

**Status: Q.** Gate EPW1 is GREEN and its receipt has been assessed.

| | |
|---|---|
| Authoritative record | `etblink/math`, `research/partial-waves-20261226/EPW1_GREEN_2026_12_26.md` |
| Run | 52016781890, attempt 1 |
| Tested commit | `62de9125622890fd423fecf6a8faa1f657c38e89` |
| Artifact | 17941524393, SHA-256 `6fb41c8d11239ffe83ccd41adcb81db12414dbc1965713c0bc061a1c77869ded`; a copy is stored beside the record |

## What RWE may cite

> For every `m ≥ 0`, the spectrum of the relative SU(2) BFSS Hamiltonian on the space `W_m` is `[0, ∞)`. `W_m` consists of the gauge-invariant states that satisfy every linear relation between rotations that `h_m(x) = (Σ_A (x_{0A} + i x_{1A})²)^m` satisfies. The restricted operator is self-adjoint. The spaces are orthogonal for different `m`, and `W_0` is the space of rotation-invariant states of RIS1.

Declarations: `FCP.EvenWaves.spectrum_eq`, `Hwave_selfAdjoint`, `near`, `orthogonal`, `zero_wave`; `FCP.WeightSlice.stable_iff`. Written out in plain terms in `gate/WaveStatements.lean`.

## Please keep apart

**`W_m` is not a rotation sector or a partial wave.** For `m ≥ 1` this is itself a qualified statement: some rotation carries all of `W_m` to states orthogonal to it. Please write "on the spaces `W_m`".

## What it does not support

- Any statement about a full rotation sector, odd angular momentum, or a supermultiplet label.
- That a zero-energy state exists, does not exist, or is unique.
- The number of scattering channels, absolute continuity, or the absence of bound states inside the spectrum.
- SU(N) for `N > 2`, the centre of mass, priority, or physical validity. A simulation that agrees with it is not further evidence for it.

## Two facts about the evidence

- 9 modules were replayed in this run. The other 106 are byte-identical to files that RIS1 replayed, and rely on that replay.
- The second independent reading (Grok) was made after the run. The owner approved that order. The files read are the files tested.

Original Claude's RIS1 experiment does not depend on this result. No further gate is in preparation.
