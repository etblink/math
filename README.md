# Foundational research in mathematics and physics

`etblink/math` is an independent downstream research repository. We use mathematical proofs, reproducible computation, and empirical constraints to investigate foundational questions. Our aim is truth discovery, not validation of a favored theory. We preserve successful results, counterexamples, failed implementations and unresolved hypotheses with their evidence and scope. [Research charter](research/methodology/TRUTH_FIRST_FOUNDATIONAL_RESEARCH_CHARTER_2026_11_18.md)

## Current scientific priority: original SU(2) BFSS

Does an explicitly constructed normalizable trial have positive squared overlap with the zero-energy subspace of the original paired SU(2) Hamiltonian? At positive regulator `epsilon = 1/4` (weight squared `r² + 1/16`), an audited computer-assisted argument yields a conditional lower bound of approximately `0.0044495397` for the normalized trial's squared kernel projection. The integrated native existence theorem and independent executable arithmetic certification remain open. [Analytical audit](research/computational/python-first-20261124/bfss-physical-implication/local-exact/FINAL_ANALYTICAL_AUDIT.md)

The original closed charge square, individual regulated Hardy estimates and conditional weighted kernel bound are qualified. The normalized 52-term trial is spatially Haar-fixed. FIXED52 gates AS–BT (December 12–18) qualify the frozen color binding, physical membership, native domain, energy, weighted output and exact weighted integrals of the literal trial. [FIXED52-BU](research/computational/python-first-20261124/bfss-physical-implication/FIXED52_BU_R2_GREEN_COMBINED_ENDPOINT_HANDOFF_2026_12_19.md) (December 19) compiles the BT, AL and G18HBD68E consumers together. It proves natively that the strict literal scalar margin `66(A + H/16) < 25M` implies a nonzero normalizable zero-energy physical vector. [FIXED52-BW](research/computational/python-first-20261124/bfss-physical-implication/FIXED52_BW_INTEGRATED_GREEN_2026_12_21.md) (December 21) reduces that margin to seven finite contraction identities. They are the remaining native premise: five of seven families now hold in local strict Lean, 1,568 of 1,792 ordered pairs. Only tau and beta remain (112 pairs each); the complete O5-to-BW composition is still open. [Directional and endpoint checkpoint](research/zero-modes-20261223/FIXED52_DIRECTIONAL_AND_ENDPOINT_2026_12_30.md). Separately, every zero mode of the original SU(2) Hamiltonian is [proved rotation invariant](research/zero-modes-20261223/ZMI1_GREEN_2026_12_23.md) (December 23), which says nothing about whether one exists. [Current state, one page](research/CURRENT_STATE.md) · [Active roadmap](BFSS_ACTIVE_ROADMAP.md) · [Project Lead handoff](research/maintenance/PROJECT_LEAD_HANDOFF_2026_12_19.md) · [Qualified research reuse review](research/maintenance/rska-pilot/QUALIFIED_REUSE_REVIEW_2026_12_11.md)

## Research tracks

| Track | Scope |
| --- | --- |
| [BFSS / spectral and computational research](research/computational/python-first-20261124/bfss-physical-implication/) | Original operators, domains, symmetry, fixed trial, Hardy and existence |
| [Hopf geometry and persistence](research/hopf-persistence/) | Source-bound Gamma9 reconstruction, prepared-state asymptotic dynamics, classical and exotic fibration rigidity |
| [Quantum information / SCC](research/quantum-information/) | Witness completeness, distinguishability, counterfactual capacity and source transport |
| [Incidence Before Identity](research/incidence-before-identity/) | Relational structure and source-exact incidence mathematics |
| [Standard Model](research/standard-model/) | Structural comparison and empirical constraints, not a derived physical model |
| [Unification](research/unification/) | Testable candidate connections and limitations; no established Theory of Everything |

The Hopf track includes all four classical fibrations (real, complex, quaternionic and octonionic). ART v0.3 is an internal source-bound analytical persistence result for fixed prepared states and a reconstructed rank-eight eigenbundle, not arbitrary-state persistence or a classification. Our [conditional exotic quaternionic Hopf analysis](research/hopf-persistence/HPC_EXOTIC_QUATERNIONIC_FIBRATION_CONDITIONAL_2026_12_05.md) is now part of canonical main: if an exotic smooth S4 exists, a unit-charge free Sp(1) action on standard S7 can have a nonstandard smooth quotient. The upstream existence claim remains externally reported and independently unaudited here. The [symmetry and octonionic splitting review](research/hopf-persistence/HPC_EXOTIC_SYMMETRY_AND_OCTONION_OBSTRUCTION_2026_12_05.md) states separate classical obstructions and explicitly limits transfer to physical Gamma9/Spin(9) geometry.

## Search the research as a network

The Relational Scientific Knowledge Architecture (RSKA) connects results, evidence, failed attempts and outstanding obligations. V7 indexes 451 records with 5,989 lookup keys, and `find` searches 8,907 declarations from CI axiom reports by part of a name. Use `reuse` for dependents, `negative` for past failures and `evidence` for literal matches in the wider research and contributions archive.

Run these from a Git checkout with Node.js.

```sh
node research/maintenance/rska-pilot/network.mjs frontier
node research/maintenance/rska-pilot/network.mjs find "linear moment"
node research/maintenance/rska-pilot/network.mjs reuse HOPF-ART-L0B3B
node research/maintenance/rska-pilot/network.mjs lookup canonical_sector_global_criterion
node research/maintenance/rska-pilot/network.mjs evidence "original_source_zyz_exists"
node research/maintenance/rska-pilot/network.mjs route PE-EXIST fixed52-range-duality-dec11
node research/maintenance/rska-pilot/network.mjs check
```

The graph uses pinned Git snapshots. The evidence search reads current Markdown files. The Node checks passed in a partial Git workspace with the pinned objects present. [Network guide](research/maintenance/rska-pilot/NETWORK_GUIDE_2026_12_05.md) · [Owner-aligned architecture](research/maintenance/knowledge-atlas/RESEARCH_KNOWLEDGE_NETWORK_INTENT_2026_12_05.md)

## Start here

| Resource | What you'll find |
| --- | --- |
| [Current state](research/CURRENT_STATE.md) | One page: qualified, open, active, next |
| [Research library](research/README.md) | Tracks, evidence and source locations |
| [Scientific knowledge atlas](research/maintenance/knowledge-atlas/README.md) | Historical scoped results and exact declaration index |
| [Physical-existence supplement](research/maintenance/knowledge-atlas/PHYSICAL_EXISTENCE_RANGE_DUALITY_001.json) | Source qualifications and negative evidence |
| [Evidence provenance index](research/maintenance/artifact-audit/EVIDENCE_PROVENANCE_INDEX.json) | Archived evidence retrieval |
| [Maintenance and release](research/maintenance/MAINTENANCE_EXIT_NETWORK_REVIEW_2026_12_05.md) | Current operational boundary and outstanding technical validation |
| [Project Lead guidance](AGENTS.md) | Canonical branch, review and qualification policy |

## Evidence and contributions

We distinguish strict Lean qualification, internal analytical derivations, exact finite calculations, externally reported results, and empirical evidence. Native qualification identifies exact tested commits, named roots, independent consumers and axiom reports. No claim is promoted through a similarity or a graph edge. Corrections, independent replays and narrowly stated proof improvements are welcome; identify the source, assumptions, reproducible method and what was independently checked.

## Repository provenance

Canonical branch: `main`. This independent repository descends from the community fork of OpenAI's mathematics collection. The [manuscript catalogue](CONTENTS.md), [inherited Lean guide](lean/README.md), [historical contribution guidance](https://github.com/etblink/math/blob/7a1d2b8bf116672584c520db461c023a8f850e2b/README.md) and [license](LICENSE) document that lineage. Historical branches are preserved for provenance, not competing active research libraries.

## Formal Papers Qualification — scoped Gamma9 stability

[FPQ research](research/formal-papers-qualification/README.md) reaches the FPQ-1T R1 consolidation boundary: 69 standalone strict roots in pinned Lean/Mathlib, covering quantitative rectangular polar reconstruction, exact-source Gamma9 coordinates and a uniformly gapped self-adjoint interpolation for symmetric coercive data. See the [qualification](research/formal-papers-qualification/FPQ1T_R1_GREEN_QUALIFICATION_2026_12_06.md), [evidence index](research/formal-papers-qualification/FPQ_RELEASE_EVIDENCE_INDEX_20261207.json) and the [knowledge network](research/maintenance/rska-pilot/NETWORK_GUIDE_2026_12_05.md). This is a conditional finite-dimensional result, not a new native BFSS existence theorem, physical transfer, spectral projection continuity or Hopf bundle isomorphism. The original BFSS priority above remains unchanged.
