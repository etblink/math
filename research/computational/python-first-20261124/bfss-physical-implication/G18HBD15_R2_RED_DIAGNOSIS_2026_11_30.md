# G18HBD15 R2 red diagnosis

November 30, 2026 Pacific. **FAILED_NATIVE_BUILD.** [Run #46457732873](https://github.com/etblink/math/actions/runs/46457732873) and [job 141985225313](https://github.com/etblink/math/actions/runs/46457732873/job/141985225313) tested exact main commit `f064ddeba28c4ff2a3b5217762bc58e7bb1a91b4`.

The 109 frozen pins and pinned toolchain passed. The R2 evaluation repair cleared the recorded sum-interchange problems. The native covariance declaration `pairedKinetic_covariance` reported exactly `propext`, `Classical.choice` and `Quot.sound`.

The remaining build errors are two deterministic `isDefEq` timeouts at the literal charge decomposition, each at the default 200,000-heartbeat bound. The log also prints an axiom-free report for the decomposition. The reported errors still block the native build, and the independent consumer did not run. [R2 contract](G18HBD15_R2_PAIRED_KINETIC_COVARIANCE_CONTRACT_2026_11_30.md).

Tested source blob `bd42a27fdead94c359bd2d5c51409b210732e6a7`, consumer blob `10f075e50d1a4832be1049ac98cb5f117af88d84` and workflow blob `e713513f319788ce0f946b0e63907a94a59a6228` match the archive receipt. [Original artifact 15397394977](https://github.com/etblink/math/actions/runs/46457732873/artifacts/15397394977) and [preserved ZIP](https://chatgpt.com/library?file_id=libfile_10a4bd8614b8819199a6810564a467e1&account_id=personal), 20,817 bytes, eight CRC-checked entries, SHA-256 `e23a7a7dcabaf4ef86454fab7044373592898e9ecf9d25e4fa46d48014a59b87`. [Decoded job log](G18HBD15_R2_original_job_141985225313.log) is retained at Git blob `7edcc5ad578383a01838de5b95a70f6413def2b4`.
