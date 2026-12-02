# G18HBD38 R4 RED diagnosis

[Run 46923270259](https://github.com/etblink/math/actions/runs/46923270259) tested `5e2538bd821eea17c6a61638f59dd968e8548f5d`. All 448 pins passed, Lake completed all 9,107 dependency jobs, and the dependency checkpoint uploaded.

The native compiler reported `originalRegulatedWeightedTau_symmetric` with exactly `propext`, `Classical.choice`, and `Quot.sound`. There were no further native theorem reports or Lean errors before the command hit its 150-second wall-clock limit and exited 124. The runner uploaded the final RED archive. The independent audit did not run. The time spent within individual later declarations is unknown.

R5 carries the completed symmetry proof forward. The integral helper now sums the charge and tau terms as smooth-core vectors and applies Core's Hilbert pairing formula to the sum once. This avoids distributing the complex integral over each of the 16 spinor summands. Lean reports checkpoints after the pointwise definition and both private helpers, so the next run can locate any remaining stall. The public statements, independent audit, timeout, and strict axiom allowlist carry forward.

| Evidence | Verified value |
| --- | --- |
| [Original job 143610727149](https://github.com/etblink/math/actions/runs/46923270259/job/143610727149) | Symmetry report and controlled exit 124 |
| Native source blob | `3a1a9f3d00743424b130cad3434bff7d35f34a06` |
| Paired audit blob | `21b0fa25fced8c5f230620a5751bbb9ca2fc418f` |
| Workflow blob | `f3e9a8dd7c8a0eace3dfa22bf3b4f6116677b20a` |
| [Original RED archive](evidence/G18HBD38_R4_RED_46923270259.zip) | Artifact 15629369469, SHA-256 `556148f0fb0c35d8ce455cb73a5e265a2216f32c98062cde01fc2ab4076af42c` |
| [Original dependency checkpoint](evidence/G18HBD38_R4_DEPENDENCIES_46923270259.zip) | Artifact 15631239536, SHA-256 `f06cd480c212c82d14d73f744c1bb266a3a00d97b061468549bd0357fb2dc0ec` |
| [Decoded original job log](G18HBD38_R4_original_job_143610727149.log) | Git blob `79c61ad03c29e2c6fc89ed8f5e81dac383dd91c0` |
