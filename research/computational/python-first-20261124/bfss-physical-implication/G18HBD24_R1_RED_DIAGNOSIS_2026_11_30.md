# G18HBD24 R1 strict RED diagnosis

November 30, 2026 Pacific. [Run 46558010192](https://github.com/etblink/math/actions/runs/46558010192), [job 142337878344](https://github.com/etblink/math/actions/runs/46558010192/job/142337878344), tested `main` commit `147f2649e270517fc96270194105fc9fca7dc8e6`. **RED_NATIVE.**

The exact-checkout preflight accepted 191 frozen pins and dependency restoration passed. The native build stopped in the color contraction of the original fermionic plane generator.

| Line | Diagnostic |
| --- | --- |
| 86 | The off-diagonal term reduced to real zero acting on a complex Fock operator. The untyped `zero_smul` rewrite did not match that scalar action. |
| 88 | The equal-color branch included `if_pos rfl`, which was both deprecated and unused. Warnings are errors in this gate. |

Both native theorem roots reported `sorryAx` after the failed proof. The independent consumer was skipped.

| Tested object | Git blob |
| --- | --- |
| Workflow | `755af7123cfbf26b15c4839159689f18ddd01a27` |
| Native source | `afc9decf2d1545c059edfb39d7d34f8cbffea21e` |
| Independent consumer | `6b05f5829f117648e0970764c708f0b42da36219` |

[Original job log](G18HBD24_R1_original_job_142337878344.log) · [Original artifact ZIP](https://chatgpt.com/library?file_id=libfile_9eb282b3caac81918ce475837576531c&account_id=personal). Artifact `15445601688`, 24,075 bytes, SHA-256 `5b722de8d2eae125494d3f38634a1670628b83c0a57eda04157d2b83e640a1b1`.
