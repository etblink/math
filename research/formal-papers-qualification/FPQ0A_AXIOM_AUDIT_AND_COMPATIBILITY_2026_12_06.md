# FPQ-0A — pinned external axiom audit preparation and compatibility boundary

Date 2026-12-06 Pacific. Status: SOURCE_AUDITED / HARNESS_SELF_TESTED / NATIVE_REPLAY_BLOCKED. No declaration-level native receipt obtained. No active BFSS gate or toolchain changed.

## Evidence inspected

External Formal Papers pin 91adefe6461210c45db016e24d90cbff62062886.

- [scripts/Axioms.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/scripts/Axioms.lean), blob 162d0dd5c6c8f37107c0190188400e26ff01a5e4: scans compiled expressions transitively, admits precisely registered megatheorem axioms in addition to the three foundational axioms, and reports a union over audited declarations. A successful audit need not imply our gate's strict allowlist.
- [scripts/KernelCheck.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/scripts/KernelCheck.lean), blob 3807f552e13bd5d9fa71180d50e135574d01bd4f: additional hygiene, baseline signature lock and optional rejection of new axioms; not equivalent to rejecting existing megatheorem dependencies.
- [lean_action_ci.yml](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/.github/workflows/lean_action_ci.yml), blob 9e96afba48c570e7cba7dc1e867b8bb9c90f4ef7: build, cache, lint and axiom audit steps. Runs returned by GitHub for this exact head SHA were successful site deployments 47633775383, 47586958733, 47579630079, not Lean build receipts. No claim that no other historical evidence exists.
- The available execution container has Node and Git, but no Lean/Lake/elan executable. A bounded git ls-remote failed with DNS resolution for github.com. Therefore no local native replay; do not represent this as a Lean RED or a mathematical failure.

## Scoped direct-import source inspection

These pinned PaperLib modules were fetched; no direct axiom/megatheorem declaration or corollary tag located in a line-based scan. This is not a transitive proof audit, not an exhaustive lexical check, and not a claim that all imports are free of additional axioms.

| Module suffix | Blob | Further imports to account for |
|---|---|---|
| AlgebraicTopology/Sphere/DivisionHopf | 106b7893dedf4c8babe4a04afd1b968a794fe8bd | Degree, HopfHomotopy, FreeHomotopy, HopfClassification, TauCeti.Analysis.CayleyDickson.Quaternion |
| AlgebraicTopology/Sphere/Degree | cb9862a96c86f159e0236b155f1e68cc1cae3230 | TauCeti.AlgebraicTopology.Singular.Sphere |
| AlgebraicTopology/Sphere/HopfHomotopy | b3516fbfa7cdcd1603270c32127d387f1570704d | ProjectiveLine, TauCeti homotopy/Hopf exactness/Hurewicz |
| AlgebraicTopology/Sphere/HopfClassification | 00d7d4b0a89437a57a347c764c541481df895792 | Degree, Bruschlinsky, Mathlib covering and TauCeti pointed sphere |
| AlgebraicTopology/Homotopy/SimpleSpace/FreeHomotopy | aa86da43551c0041fee259cd8fabe7cd5238f9bc | SimpleSpace.Basic, wedge sums, universal covers, homotopy product |
| Algebra/NonAssociative/Module | d47e30c207cb916236c1227ec96b9773459a5967 | Alternative |
| LinearAlgebra/QuantumInformation/FermionicCAR | 0efd1261235e88323f9656e7212b0b04603c4ba4 | Mathlib complex, ZMod, Hermitian matrices |
| LinearAlgebra/QuantumInformation/QuantumChannel/HilbertSchmidtNorm | 0737dce90d2f79a556a8721f6795e161df1fe68a | QuantumChannel.Defs, TauCeti.Analysis.Matrix.Frobenius |

## Concrete toolchain incompatibility

The project's TauCeti pin is 3bed7e37f3c504a99e8c07e9f309540812a7aa90; external pin d91980bdc255e6e50506be147ad9bcb88eb9fcc0. The old pin recursive tree returned 12,078 entries, not truncated. It has TauCeti/Algebra/Octonion/{Basic,Derivation,Fundamental}.lean and TauCeti/LinearAlgebra/CliffordAlgebra/Bivector.lean, but NOT the new paths TauCeti/Analysis/CayleyDickson/Quaternion.lean, TauCeti/Algebra/CayleyDickson/{Basic,Quaternion}.lean or TauCeti/LinearAlgebra/CliffordAlgebra/Bivector/Basic.lean. Direct fetch of each at the old pin returned 404; each exists at the new pin. The real division-octonion model at the new pin is CayleyDickson of real quaternions, not automatically interchangeable with any old split octonion definition. Do not infer equivalent signatures or representations from names. This is a real API/representation compatibility boundary, not just a Lean version number. The least disruptive route is a small original-carrier proof or explicit independently audited adapter, not importing the whole external tree.

## Exact native receipt contract

[fpq0_axiom_audit.mjs](fpq0_axiom_audit.mjs) stages 23 roots over six source-pinned modules, including 2 deliberate megatheorem controls. The positive roots demand a subset of propext, Classical.choice and Quot.sound; missing or duplicate reports, forbidden axioms, and unexpected control results fail closed. The negative controls are the octonionic degree obstruction and RH pillar; both must exhibit their intended additional axiom and no other nonstandard axiom, otherwise the run stops. The ordinary RH equivalence is separately tested.

The parser/allowlist fixture logic was executed directly in the JS analysis environment: 10/10 (3 successful inputs; 7 deliberate reject inputs). This is a harness logic test, not an end-to-end Lean run. Command for a separately provisioned external checkout:
    node fpq0_axiom_audit.mjs --self-test
    node fpq0_axiom_audit.mjs /absolute/formal-papers /absolute/new/receipts

The runner checks exact git HEAD, tracked cleanliness, manifest content hash, dependency HEADs and tracked cleanliness, expected source blobs, actual Lean version, and builds each module. Raw stdout/stderr and exact #print axioms source are retained. It writes build artifacts in the external checkout and receipts outside it. It does not install dependencies, dispatch CI, or modify this project's Lean tree. It is intentionally strict about checkout layout; symlink/shared caches and ignored/untracked inputs must be scrutinized independently before scientific promotion. No proof of clean-from-source compilation, compiled artifact authenticity or independent consumer equivalence is supplied by the harness alone. Any output-format or path incompatibility is an implementation blocker to preserve, not grounds to relax the allowlist.

Next: provision a separate checkout (no upgrades to main) and execute this receipt contract when native execution is authorized. Continue original-carrier analytic and exact controls in parallel only within the scoped branch; keep native physical existence priority on main.
