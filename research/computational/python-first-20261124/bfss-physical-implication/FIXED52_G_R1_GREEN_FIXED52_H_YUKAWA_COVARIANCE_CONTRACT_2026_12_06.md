# FIXED52-G qualification and FIXED52-H contract

## FIXED52-G R1 is GREEN_QUALIFIED

[Run #47696858801](https://github.com/etblink/math/actions/runs/47696858801), attempt 1, passed on `main` at `1d55fbb7db78af13dff1c95497c8ce288edd4c72`. [Job #146231709749](https://github.com/etblink/math/actions/runs/47696858801/job/146231709749) built 9,289 dependency jobs. The four native reports, three independent reports, and nine rebuilt donor reports listed only `propext`, `Classical.choice`, and `Quot.sound`. Native compilation exited with code zero and qualification emitted `BFSS_FIXED52_G_SPATIAL_SCALARS_SOURCE_INDEPENDENT_STRICT_GREEN`.

The exact orbital action preserves the two polynomial invariants and the literal Gaussian profile at each width. The qualified reduction `normalized_fixed52_haar_of_core_covariance` gives the original Haar identity whenever the row cores transform on the generating star planes.

The original ZIPs matched the GitHub SHA-256 digests and passed CRC verification. Every dependency archive member matched the corresponding qualification archive member byte for byte.

| Original artifact ID | Archive | SHA-256 |
| --- | --- | --- |
| 16008298315 | [Qualification](../../../maintenance/artifact-audit/originals/run_47696858801_artifact_16008298315.zip) | `d37ca70333e571a4563df768dc89fad77c97453781920244cb860670b6cfebbc` |
| 16007749966 | [Dependencies](../../../maintenance/artifact-audit/originals/run_47696858801_artifact_16007749966.zip) | `9d90d97fbdd57da551cdb9f173a8ea4d16d359946725d24518c011f45cd9c7a9` |

## FIXED52-H R1 is pending strict CI

The qualified Majorana column and gamma intertwining identities give the covariance of the literal ordered color bilinear on each original star plane. For the source plane with Fock factor $U$ and spatial matrix $O$, the candidate proves
$$
U K_{aj} U^{*} = \sum_k O_{kj} K_{ak}.
$$
The orbital pullback contracts those spatial columns twice. Orthogonality recovers the unrotated color entries, so the $Y$ and $\Phi$ polynomial operators transport with their original order. Evaluating their $S$ and $\Phi$ families on the frozen seed then gives the pointwise rotation identity conditional on that seed being fixed by the plane.

| Source | Lean roots |
| --- | --- |
| Native | `orderedBilinear_conjugation`, `colorEntry_spatial_transport`, `coreY_spatial_transport`, `phi_spatial_transport`, `lowFamilies_spatial_transport` |
| Independent original-source consumer | `original_yukawa_plane_covariance`, `original_fixed52_low_cores_plane_covariance` |

The independent audit rebuilds the frozen-seed consumer and uses the original Fock and orbital rotations. The local Lean check uses source definitions and donor interfaces. [Manual qualification workflow](../../../../.github/workflows/bfss-fixed52-h-yukawa-covariance-strict.yml)

The remaining hypotheses for FIXED52-G’s Haar reduction are the ordered H3 core covariance and fixedness of the actual frozen seed on the generating planes. Gauge equivariance, weighted graph membership, and the weighted energy and charge comparison remain separate obligations.

## FIXED52-H R1 RED; R2 bounded elaboration repair (December 7)

[Run 47783665169](https://github.com/etblink/math/actions/runs/47783665169), candidate `5b189279bc470fe492ad130c69c3f55a447b6b2d`, job [146508454709](https://github.com/etblink/math/actions/runs/47783665169/job/146508454709): preflight, 9,056 dependency jobs, frozen-seed donor, and all five native roots passed; native exit 0. The independent consumer failed at line 83 (`whnf`) and theorem line 63 (`isDefEq`) at the default 200,000 heartbeats. Downstream missing declaration and sorryAx are consequential; strict qualification remains RED. No mathematical counterexample established. Original archives retained in Actions: [qualification 16045230454](https://github.com/etblink/math/actions/runs/47783665169/artifacts/16045230454), service SHA256 `95bcb3a1adefa6637d53cee5cbd7884107c5c7c0ca86fbb4d0c202374200bf81`; [dependencies 16043388720](https://github.com/etblink/math/actions/runs/47783665169/artifacts/16043388720), service SHA256 `72d18c5989a0875e66550052188d1363672f2de4d5f9766727f0fb9e53de7b1b`. Local byte rehash and permanent ZIP custody pending.

R2 changes only the independent consumer's declaration-local elaboration budget to 1,000,000 heartbeats for `original_yukawa_plane_covariance`. No theorem statement, proof expression, native source, donor pin, allowlist or external dependency changed. Exact R2 audit blob `0943510bb3e6292c9c711ef091c0b49e34341400`; same native blob `59de61948350f7e9c6a66a618bfdb5e6274610e5`. The same 150-second independent wall-clock limit and strict eight reports remain. If the retry fails on the real-to-complex change again, factor the conversion as a carrier-generic scalar restriction lemma rather than repeatedly escalating resources. R2 pending strict CI.

## FIXED52-H R2 RED; R3 structural repair (December 7)

[Run 47786368327](https://github.com/etblink/math/actions/runs/47786368327), candidate `866710d4a64b536f8505ce25c7b9807f7b5d28c4`, job [146517478005](https://github.com/etblink/math/actions/runs/47786368327/job/146517478005): preflight, all 9,056 dependency jobs, frozen-seed donor and five native reports passed. Native exit 0. Independent consumer terminated at the unchanged 150-second wall limit, exit 124, before either consumer root report. No sentinel; R2 RED. Raising the declaration-local heartbeat budget did not repair the problem. Evidence ZIPs retained in Actions: [qualification 16044979320](https://github.com/etblink/math/actions/runs/47786368327/artifacts/16044979320), 22,989 bytes, service SHA256 `d62f2feab727eaa8a52232bfcdd74598bb55f3cd83bc89500253b225be8d6b9f`; [dependencies 16046665999](https://github.com/etblink/math/actions/runs/47786368327/artifacts/16046665999), 21,707 bytes, service SHA256 `798ab3dd476a7b33d103358c6700a01f0a4961397d8b5233f41c79da8f0421e9`. Local byte rehash and permanent ZIP custody pending; do not confuse service digests with independent verification.

R3 adopts the reviewed isolated draft at [a28b681](https://github.com/etblink/math/commit/a28b681601a5abe21e2db546f6ec8cc58738d6ff). The original source bridge is proved before marking originalTrialK locally irreducible. The carrier-generic ordered_yukawa_transport and sandwich_of_complex_sum avoid specializing sum rewrites and real/complex scalar conversion to the original Fock carrier. The first root report is moved immediately after its theorem to localize failures. Default 200,000 heartbeats restored; 150-second native and consumer limits unchanged. No new imports, dependencies, theorem statements or axioms; same native blob `59de61948350f7e9c6a66a618bfdb5e6274610e5`, revised consumer blob `f0e54e7ef7df8d4744d38bd90b5d6aafdec4704c`. The pinned Mathlib lemmas are Complex.coe_smul and Unitary.conjStarAlgAut_apply. Source-reviewed only, native compilation unavailable locally, R3 pending strict CI. The research branch remains a retained provenance checkpoint, not a second active frontier.
