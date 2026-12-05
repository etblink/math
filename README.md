# Foundational research in mathematics and physics

`etblink/math` is an independent research repository. We use mathematical proofs, reproducible computation, and empirical constraints to investigate foundational claims. We record what holds, where an argument fails, and what could distinguish competing explanations. [Research charter](research/methodology/TRUTH_FIRST_FOUNDATIONAL_RESEARCH_CHARTER_2026_11_18.md)

## The current BFSS question

Does an explicitly constructed trial state have positive squared overlap with the zero-energy subspace of the original paired `SU(2)` BFSS Hamiltonian? For regulator `epsilon = 1/4`, an audited computer-assisted argument gives a lower bound of approximately `0.0044495397` for the normalized trial’s squared kernel projection under the audited analytical premises and accepted exact finite certificates. [Analytical audit](research/computational/python-first-20261124/bfss-physical-implication/local-exact/FINAL_ANALYTICAL_AUDIT.md)

Lean results include the common-square identity for the original closed supercharges, full charge covariance on the paired smooth core, and the extension of the plane action to the original Hilbert space. The integrated Lean existence theorem and independent certification of the executable arithmetic remain open. The roadmap tracks the closed-domain covariance, compact reduction, Hardy estimates, and trial-state work that connects these results. [Active BFSS roadmap](BFSS_ACTIVE_ROADMAP.md)

## Related research

The broader program includes Hopf geometry and Incidence Before Identity, quantum-information approaches to witness completeness and identifiability, and comparisons across candidate frameworks. The Standard Model and precision observations provide empirical benchmarks for claims about nature. [Research tracks](research/README.md)

## Start here

| Resource | What you’ll find |
| --- | --- |
| [Research library](research/README.md) | Research tracks, source locations, and evidence indexes |
| [Scientific knowledge atlas](research/maintenance/knowledge-atlas/README.md) | Scoped results, dependencies, and routes for reusing earlier work |
| [Physical-existence supplement](research/maintenance/knowledge-atlas/PHYSICAL_EXISTENCE_RANGE_DUALITY_001.json) | Current Lean qualifications, candidate contracts, and failed-run diagnostics |
| [Evidence provenance index](research/maintenance/artifact-audit/EVIDENCE_PROVENANCE_INDEX.json) | Archived evidence and its retrieval paths |
| [Repository maintenance register](research/maintenance/README.md) | The canonical `main` branch, historical checkpoints, and workflow provenance |

## Evidence and contributions

We distinguish Lean-checked statements, analytical derivations, exact finite calculations, and empirical findings. A native qualification identifies the tested commit and exact statements, with a separate consumer and recorded axiom reports. We preserve failed runs, counterexamples, and scope limitations alongside successful results. [Evidence rules](research/maintenance/knowledge-atlas/README.md#evidence-rules)

Corrections, independent replays, and narrowly stated proof improvements are welcome. Identify the claim and its source, state the assumptions, and include enough detail to reproduce the result. Describe the tools used and what you independently checked.

## Repository provenance

This repository descends from the community fork of OpenAI’s mathematics collection. The [manuscript catalogue](CONTENTS.md), [inherited Lean library guide](lean/README.md), and [earlier README and manuscript contribution guidance](https://github.com/etblink/math/blob/7a1d2b8bf116672584c520db461c023a8f850e2b/README.md) document that lineage. [License](LICENSE)

**Project Lead navigation:** [Research knowledge network — owner-aligned direction](research/maintenance/knowledge-atlas/RESEARCH_KNOWLEDGE_NETWORK_INTENT_2026_12_05.md).
