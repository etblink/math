# G18HBD54 R1 native failure

December 3, 2026 Pacific. [Run #47225674071](https://github.com/etblink/math/actions/runs/47225674071), attempt 1, tested `404031fb2449bff1608f28760ce231c0b0d49f5c` on `etblink/math:main`. The [job](https://github.com/etblink/math/actions/runs/47225674071/job/144679207031) passed exact preflight and completed 9,351 dependency jobs. Native compilation exited 1. The independent consumer was skipped.

The first native error was an unresolved `PairedPlaneStep` at line 100. The declaration belongs to G18HBD30. The focused R1 test had put it under G18HBD31. The native log then reports deterministic weak-head-normalization timeouts at lines 126 and 132 in compact graph membership. The continuity and multiplication roots each reported only `propext`, `Classical.choice`, and `Quot.sound`. The membership root failed to compile.

R2 uses the source namespace and checks signed-word preservation for an explicit set with pushforward and pullback hypotheses. Its closure step works in an arbitrary topological carrier. The final theorem specializes both helpers to the original minimal closed graph using the qualified plane transport theorems.

| Original evidence | Verified receipt |
| --- | --- |
| [Failure archive](run-evidence/G18HBD54_R1_RED_47225674071.zip) | Artifact 15784978938, 48,274 bytes, 11 entries. SHA-256 `85240d3936fdb9a9ad86cdf048f7574ab375526f965ceb67d95b4a77a115af02` |
| [Dependency checkpoint](run-evidence/G18HBD54_R1_DEPENDENCIES_47225674071.zip) | Artifact 15787306028, 47,271 bytes, 9 entries. SHA-256 `f2a2313422d98475649b11b9f38a469ed7a5498537b63d7dc0bb32eddef64a87` |

Both original archives passed ZIP integrity checks and matched the provider digests and tested blob manifest.

| Tested source | Git blob |
| --- | --- |
| Native source | `b6f6a5b97f7433af6f9d0513543274a4eac18eda` |
| Independent consumer | `8310f5fb7362ebca22fecb66d678ec8092333ba6` |
| Manual workflow | `67f81cc73eeba6a59307dece04f7c0c3489d08a2` |
