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

## FIXED52-H structural repair — isolated draft while R2 runs

Branch `research/fixed52-h-structural-repair-20261207`, based on exact R2 launch `866710d4a64b536f8505ce25c7b9807f7b5d28c4`; no canonical source or workflow changes on main. Draft audit blob `ed9794143289e8703dab432816ff872fee82ec67` at `ba9ad11f0174d600a1a93137fe9cf203f8e048cb`. Do not activate this branch's inherited main-only workflow. Native and independent root statements, all imports, operator order, cyclic colors, Gamma9 source convention and frozen-seed hypothesis remain unchanged. Restore default 200,000 heartbeats. Three private helpers: `ordered_yukawa_transport` handles the finite sum and scalar manipulation for any complex algebra; `sandwich_of_complex_sum` converts the automorphism and real weights without unfolding the concrete Fock space; `originalTrialK_ordered` gives a named source bridge before marking `originalTrialK` locally irreducible. No new external dependency. Pinned Mathlib references: [Unitary.conjStarAlgAut_apply](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/Star/UnitaryStarAlgAut.lean) and [Complex.coe_smul](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/LinearAlgebra/Complex/Module.lean), latter blob `2888e10ff4f8a035a78d19ff1064404f9950fa7d`. Prior successful G18HBD67B R2 explicit evaluation and G18HBD68C R2 abstract norm repairs guide this design. Source-reviewed draft only; no native compilation, no proof qualification, no R3 launcher or dispatch. Review R2 evidence before choosing whether to adopt the draft, and re-pin a fresh exact candidate if adopted. Retain R2 regardless of result.
