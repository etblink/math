# RWEX1 receipt: custody check

The owner supplied the artifact ZIP on 2026-12-23. The green record in `etblink/math` lists it as not yet preserved and expiring 2027-03-23.

| Check | Result |
|---|---|
| Size | 25,631 bytes, as recorded |
| SHA-256 | `c9c7fc7f92e1acfadd5bd53575341415b96cdf6f04c292fd639e95ca87017748`, equal to the recorded provider digest |
| ZIP CRC | 21 members, no errors |
| Tested commit | `7dbb0506a77151ad20728a0134e2c82631ec1269` in `tested-sha.txt`, `preflight.log` and `workflow-identity.txt` |
| Four module blobs, three donor blobs, workflow, qualifier | equal to the blobs of that commit in the repository |
| `lean-toolchain`, `lake-manifest.json` | SHA-256 equal to the files at that commit |
| Results | four `MODULE … PASS` lines, `BFSS_RWEX1_STRICT_PASS`, 12 roots, axioms `propext`, `Classical.choice`, `Quot.sound` only |

I compared receipts with sources. I did not rerun Lean. The dependency "has local changes" warnings are in the logs as produced.
