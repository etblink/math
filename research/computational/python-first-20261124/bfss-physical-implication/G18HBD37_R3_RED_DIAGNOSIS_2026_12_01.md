# G18HBD37 R3 RED diagnosis

G18HBD37 R3 is **RED** on `c8c3fd945377da74b37fffc6e7de3ac39a5073ed`. The exact preflight passed all 430 frozen blob pins. Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` matched the contract. The independent audit did not run.

The smoothness, gradient, cutoff product rule, and pointwise tau application each reported only `propext`, `Classical.choice`, and `Quot.sound`. The only native error was a deterministic timeout at `whnf` on line 139, where `refine` specialized the abstract finite-sum lemma with an inferred generator argument. Both anticommutator axiom reports inherited `sorryAx` from the failed proof.

R4 gives the original single-plane tau map and generator summand explicit names and proves their plane-wise identity using the qualified G14 theorem. It passes both operator families and the plane-wise proof to the finite-sum lemma before matching the result against the native goal. The existing 800,000-heartbeat budget still applies to the four-plane specialization.

| Evidence | Verified value |
| --- | --- |
| GitHub | [Run 46821754281](https://github.com/etblink/math/actions/runs/46821754281) and [job 143256949729](https://github.com/etblink/math/actions/runs/46821754281/job/143256949729) |
| R3 native source blob | `c7f36da3e9b44c3e38a7e5ea8fa3767d5878fe0e` |
| R3 independent consumer blob | `9b722bc6d3de5fb7ab8dcb578a4a271dadbdfa57` |
| R3 workflow blob | `acc1a54135afbb02bf7d1eff375b48b9a1502de8` |
| Original archive | [R3 RED evidence](https://chatgpt.com/library?file_id=libfile_feb72141ddc08191a58ba10f3f20d59e&account_id=personal), GitHub artifact 15576197867, 36,512 bytes, all eight ZIP entries passed CRC verification |
| Archive SHA-256 | `63d95a55ab3588baef03cd1284a124b58d65371db35a0aab92b0c84f52a44cf1` |
| [Decoded original job log](G18HBD37_R3_original_job_143256949729.log) | Git blob `7faeefc335082ff625d22dc7e94ba44e52da8443` |
