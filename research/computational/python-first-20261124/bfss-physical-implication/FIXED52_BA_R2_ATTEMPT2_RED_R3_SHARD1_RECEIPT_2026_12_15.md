# FIXED52-BA R2 attempt 2 RED — R3 single-shard receipt correction

Run [49600048186](https://github.com/etblink/math/actions/runs/49600048186), exact candidate 0b1416b4c5ae25da68a20d935c40d07586b7cecd. Attempt 1 qualified shards 4–7; shards 0–3 blocked on R1 completion assertion. Attempt 2 qualified shards 0,2,3, with shard 1 alone failing during artifact metadata validation, job 152840696298. Exact error at recovery archive line 60: size/digest assertion. Root cause: R2 copied the shard1 SHA256 with one missing f, 63 hex characters rather than 64. Artifact 16904555989 has size 23613289 and provider SHA256 d86d11273e82edc6f8225d67c02f33f0eee54ff78e6669760269f17d5f251f13; confirmed by original R1 shard1 job 152636576675 upload log and artifact metadata. No Lean failure. R3 corrects that one pin only, retains all digest checks and existing proof assembly algorithm. Single matrix shard [1]. R1 complete. No rerun of seven qualified shards. No Lean source change; no local Lean execution. R3 source-reviewed, not dispatched. The original R2 wrapper blob d1d9cecd7fbe1b9614a394ddfd742346200d2ce3, corrected blob 2b91721f00fdf8b30c4ebdee3baf8c3b3ab81c0d.

Seven qualified final archives for future global assembly (provider metadata, not independently downloaded here):
| Shard | Attempt | Artifact | Bytes | SHA256 |
|---|---|---|---|---|
| 0 | 2 | 16923852779 | 43934691 | 00108cafb7d4ceba90ffd3c6247ad94f9299a91e60edfd670fd4ca1bf0fdd9bd |
| 2 | 2 | 16924040787 | 47028124 | f136cf7d35f1d6b504f1d8718114ad0ce033d96ece7b2538037a937e1adaecb3 |
| 3 | 2 | 16923685931 | 46862168 | 6f0d0887301df8463ac7f009113ba7b9a11a4f7fa216014d1b7b9e80f1c9ef88 |
| 4 | 1 | 16911563315 | 45762987 | 65ae9b44aea0f0127084813ac800d0d88ad4eb2d7e98cefb9598ae4ca9302b43 |
| 5 | 1 | 16913037100 | 46774306 | 8e6959ec6dfd60f0a9eb1663d1070f710600e38a4920a4ed1a37b85cf344f1d7 |
| 6 | 1 | 16913266317 | 46822943 | 13d0dda7aa33b088ad2384e5b6870b6e348b3cb76520e0df509e13accf81817c |
| 7 | 1 | 16911339227 | 46718859 | ee1050bcee3fff56f3fed803f22d1c0cb72ddd99fdcd14f2a0b9a73852a1886b |

Use exact historical attempt/job qualification evidence and binary/source hash verification during global assembly. All remaining local B/T proofs for shard1 already compiled and replayed in R1. R3 must qualify the missing shard assembly. No claim of global exchange or milestone closure.
