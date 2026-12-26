---
status: complete
---
# Independent mathematical reading review: even partial-wave spectrum candidate

**Reviewer:** Grok (xAI model family; different from candidate author).  
**Date:** 2026-12-26.  
**Candidate:** `d471c8038d54f24004f51f8b831c69bd35a6f833`.  
**Repository:** `etblink/math`.

Mathematical reading review only. Independently inspected the result statement, proof obligation and the `Reducing` module. Did not recompile or reconstruct dependencies. No qualification, no candidate modification.

## Verdict

**CONDITIONAL PASS**

The definitions `Relation`, `T` and `W` capture the intended rotation behavior of the polynomial `h_m` without introducing a weaker or unintended subspace. The `not_regular` criterion is correctly stated for the operator domain, applies at `E = 0`, and uses approximate charge pairs. The uniform lower bound for the multiplied trial functions follows from the rank-three condition and rotational averaging. The connection between the approximate charge construction, the reducing projection, self-adjointness and the stated spectrum is sound. Distinct `W_m` are orthogonal and `W_0` recovers the rotation-invariant space of RIS1. The analytical interpretation as rotation type `(2m,0,0,0)` with a fixed magnetic label is correctly separated from the formal statement. No first invalid inference was found. The only material caution is that the prose reading (A) must remain explicitly distinct from a full isotypic-sector characterization.

## Assessment

- **Definitions.** `W_m` is the joint kernel of all linear relations satisfied by `h_m`. This is the standard relational definition of the closed subspace of states that transform exactly as `h_m`. It does not introduce a weaker subspace: any state that fails a relation satisfied by `h_m` is excluded. It does not introduce an unintended larger subspace: the relations are precisely those of `h_m`.
- **`not_regular`.** The criterion assumes `H = A²` with `A` symmetric on its domain, and that every vector in the domain of `H` is the image under `A` of a vector in the domain of `A`. Approximate pairs `A u ≈ g`, `A g ≈ E u` with `u` in the subspace exclude a bounded inverse of `H - E` on that subspace. The argument applies at `E = 0` without special casing. The operator-domain assumptions are explicit.
- **Uniform lower bound.** The rank-at-most-three condition on `x xᵀ` yields the constant 8/9 after averaging over the 72 ordered pairs of axes. The averaging is justified by the rotational invariance of the underlying trial function. The bound is uniform in the angular variables and supplies the required positive multiple of `L^{4m}`.
- **Connection to the spectrum.** The approximate charge pairs, the reducing property of the joint projection, and the self-adjointness of the restriction are chained correctly. For `E ≥ 0` the absence of a bounded inverse implies that every such energy is in the spectrum of the restriction. For `E < 0` the existing CLA6 argument applies because the subspace reduces. Eigenvalues inside the continuous spectrum are not excluded, as correctly noted.
- **Orthogonality and RIS1.** Distinct `W_m` are orthogonal because they transform under different characters under the rotation in the plane `(0,1)`. `W_0` is exactly the space of rotation-invariant states, so the `m = 0` case recovers RIS1.
- **Analytical interpretation.** The reading that `h_m` is a highest-weight vector of type `(2m,0,0,0)` and that `W_m` is the partial wave `ℓ = 2m` with a fixed magnetic label is correctly labelled as a reading, not part of the formal statement. The formal statement establishes only the relational definition and the phase under the `(0,1)` rotation. A full isotypic-sector characterization and the supermultiplet label `R` are not claimed and are not established.

## Overstatements in the prose

None that rise to a material defect. The result document correctly separates reading (A) from the Lean statements, notes that nothing is said about odd `ℓ`, the multiplet label, uniqueness of channels, absolute continuity or zero-energy states, and disclaims novelty. The phrase “the spectrum is `[0, ∞)`” is the set-theoretic spectrum of the restriction; it does not claim absolute continuity or absence of embedded eigenvalues. This is accurate.

## Independently executed checks

- Inspected `RESULT_2026_12_26.md`, `PROOF_OBLIGATION.md` and `Reducing.lean` at the candidate pin.
- No recompilation or dependency reconstruction was performed. The Mathematics Project Lead’s local compilation and proof-replay receipt remains author evidence.
- No residual experiment from the RWE repository was duplicated.

## Limitations

Reading review only. Full Lean recompilation was not performed. The analytical identification of `W_m` with a full isotypic component of type `(2m,0,0,0)` remains a reading, not a formal theorem. No claim of novelty, odd-partial-wave exclusion, scattering multiplicity or zero-energy-state existence is made or inferred.

## Recommendation to the Mathematics Project Lead

Accept the candidate as a local analytical result with the stated limitations. No mandatory mathematical repairs. Optional improvement: make the distinction between the relational definition and a full isotypic characterization even more explicit in the result document if a later gate is planned. Original pins unchanged; no qualification or merge authorized by this review. Awaiting formal disposition.
