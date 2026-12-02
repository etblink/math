# G18HBD38 R5 RED diagnosis

[Run 46927304899](https://github.com/etblink/math/actions/runs/46927304899) tested `5db88620ea7b948b357f474cf76db78cc57ac9ae`. All 450 pins passed. Lake completed all 9,107 dependency jobs and GitHub uploaded both evidence archives.

The native symmetry theorem reported exactly `propext`, `Classical.choice`, and `Quot.sound`. Lean reached the checkpoints for the pointwise value definition, the smooth-core integration helper, and the abstract symmetry pairing helper. It then hit a deterministic `whnf` timeout at line 103 in the public integrated pairing theorem with the default 200,000-heartbeat budget. The unknown-constant and unsolved-goal errors in the diagonal theorem followed the missing pairing declaration. The direct native command exited 1 and the independent audit did not run.

R6 gives the abstract integration lemma the final integrand and its pointwise equality as explicit inputs. The concrete pointwise specialization is checked separately with a scoped 800,000-heartbeat budget and its own checkpoint. The public pairing then applies the abstract proof with the exact public terms already present on both sides. The checked symmetry and core integration proofs, public statements, paired audit, and CI command limits carry forward.

| Evidence | Verified value |
| --- | --- |
| [Original job 143625602229](https://github.com/etblink/math/actions/runs/46927304899/job/143625602229) | Deterministic Lean timeout and native exit 1 |
| Native source blob | `77f58ca13f0027138261a149072ca8f2316d3e88` |
| Paired audit blob | `21b0fa25fced8c5f230620a5751bbb9ca2fc418f` |
| Workflow blob | `fad575ed00e2e89bec9760369be4e515f6a3d962` |
| [Original RED archive](https://chatgpt.com/library?file_id=libfile_8f923d77f4848191b1da8e25436dfe35&account_id=personal) | Artifact 15632719240, SHA-256 `319f24b617243a939e42f45631df3a794291d80565dce388026fcf3ff7e9432d` |
| [Original dependency checkpoint](https://chatgpt.com/library?file_id=libfile_b2241d3ce8688191a78fed28833e0c86&account_id=personal) | Artifact 15631907420, SHA-256 `058bec30865287087dfb58e9504d0d7b7bb0382852cee1ac7e4452494264bf0d` |
| [Decoded original job log](G18HBD38_R5_original_job_143625602229.log) | Git blob `7ebaa8b8fbc1fa9149b094a43a14cdc486adfb25` |
