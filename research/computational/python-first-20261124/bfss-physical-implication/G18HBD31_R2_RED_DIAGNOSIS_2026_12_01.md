# G18HBD31 R2 strict RED diagnosis

December 1, 2026 Pacific. [Run 46693987045](https://github.com/etblink/math/actions/runs/46693987045), [job 142808795424](https://github.com/etblink/math/actions/runs/46693987045/job/142808795424), tested `main` commit `127cdc2424c317d38fb008dd9d6db61084322014`. **RED_NATIVE.**

Exact checkout, all 344 frozen pins, and pinned Lean and Mathlib restoration passed. The real-matrix membership and local-instance style diagnostics from R1 did not recur. The first remaining error was the failure to synthesize `IsTopologicalGroup RotationAmbient` at line 97 when defining the topological closure. A second error referenced the same class in the closedness proof. The closure declarations then produced downstream errors and all three native reports included `sorryAx`. The independent consumer and strict checker were skipped.

R3 constructs each factor’s topological group instance separately, using the symbolic-dimensional Fock carrier to construct its instance before specialization. It combines the instances by the pinned product construction and registers the ambient instance locally for the closure lemmas. The native generators and signed word definitions remain as tested in R2.

| Tested object | Git blob |
| --- | --- |
| Workflow | `30a1c4bb06e0dea212c7048236d0875ac83c52f3` |
| Native source | `e4ecb76c6270eb2a3374c0f3b394ecf6db68f05c` |
| Independent consumer | `9b55917f31ae907363b29e734651f5af06a1559e` |

[Original job log](G18HBD31_R2_original_job_142808795424.log) · [Original artifact ZIP](https://chatgpt.com/library?file_id=libfile_865d089de6788191b6737adef4747f74&account_id=personal). Artifact `15514599502`, 30,109 bytes, SHA-256 `d6d3425dedce09d7db482c74c52ebfbdd3d8d7dbaa1032cb65f4aa40947aa409`.
