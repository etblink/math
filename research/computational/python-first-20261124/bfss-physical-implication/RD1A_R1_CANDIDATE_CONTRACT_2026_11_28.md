# RD1A R1 — original weighted-column to natural kernel adapter

2026-11-28 Pacific. Baseline 43cfda7bc75326b988fc52afce08568e2a2e2f99. Owner-authorized Project Lead continuation under scoped release. RD0 R2 strict #46206746391 accepted. This contract releases only RD1A R1 for source staging and manual dispatch. No source-status promotion before original strict evidence inspection.

## Statement and split

For actual AlgebraData 2 M and GaugeData G use T=originalMinimalPhysicalHilbertChargeColumn M G, H=originalMinimalPhysicalNormalizedHamiltonian M G, R=originalReciprocalHilbertOutputCLM hε, and trial t : T.domain of norm one. Let z be an actual originalWeightedPhysicalChargeColumn graph output at t, with ε>0. Let P be a bounded linear operator on the actual physical Hilbert space, explicitly assumed idempotent, symmetric in the complex inner product, contractive, fixing t, and reducing H in the sense that each u : H.domain admits v : H.domain with v=P u, Hv=P Hu. Suppose K>=0 and for each v in H.domain fixed by P,

||R(T v_T)||² <= 16 K ||H v||²,

where v_T is the original source domain inclusion. The strict certificate premise is K (||z||²/16)<1. Prove existence of k : H.domain with Hk=0 and ||k||² >= 1-K (||z||²/16). Consumer specializes literally to pairedAlgebraData and pairedGaugeData and extracts nonzero k.

Derive fixed-input pairing from BE weak form and CERT-P0, norm symmetry, Cauchy–Schwarz and exact factor sixteen; extend via P, then use RD0. No independently assumed normalized pairing or surrogate H/T/R, no inversion of unbounded multiplier. This microgate treats the aggregate Hardy inequality and reducing projection as explicit hypotheses. RD1B will use CSQF2 natural-square equality, CSQF1 individual output, actual reciprocal coordinates and finite PiLp norm summation to discharge the aggregate bound from per-charge Hardy on fixed inputs. Separately qualify compact-flow projection, G16/Hardy, trial admissibility and finite source binding. No native full existence claim and no fresh witness computation.

## Pinned donor review

- RD0 543d9e5ce9f757bbc0684bce4a5e6b95d2b4c687, consumer 10ca073b9d42c74fb845a0d0715792dae5ff20bf, strict workflow at 966cee998be146403e0da6a91b0090f710ce9b9d:.github/workflows/bfss-rd0-range-duality-strict.yml blob da5c19bdbf2dca45ae421048ae992d1cefe3fd13.
- BE 0afafb8eae4b5efdbd4f95eff2ae1e9352dfe7c5: weakForm_iff and selfAdjoint, actual normalized H.
- CSQF2 ca2776b68a78a9306d3143743316bc258b7b889c: source_hamiltonian_domain_le; paired_native_common_square remains donor for RD1B, not a substituted assumption.
- CSQF1 4ebad73518a7eb148c6d8909c6ed3c94cc65f5fd: actual native coordinate and normalization donor.
- CERT-P0 f3b4645d85cd611b48cc6f480857659c0b5934c2: originalWeightedChargeGraph_pairing.
- RADC2B 45aa19082616ae874bf642f336d9a7c5fa1fd6f9; RADC3 6aff6416d341738a1f55e6aaad107f4726f1e34f: original reciprocal column and weighted graph.
- Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612, Lean 4.34.1. InnerProductSpace/Basic.lean 75aac879ab48e009bb05b5a71a189750e85382e9: norm_inner_symm, norm_inner_le_norm; Analysis/Complex/Norm.lean 0e2b6317a777c4d168a9098fb17ad33323efd4c3: Complex.norm_div and norm_ofNat. Reuse RD0 Mathlib pins. Original CSQF2 archived workflow and RD0 accepted workflow immutable historical references.
- Final analytical audit and fixed exact integration receipt remain unchanged. No optimization or additional fixtures.

## Acceptance

New source BFSSRD1AOriginalWeightedRange.lean; independent actual paired consumer BFSSRD1AOriginalWeightedRangeIndependentAudit.lean. Required source axiom reports originalHamiltonianChargeInput, original_weighted_range_pairing, original_kernel_of_weighted_hardy; consumer pairedNonzeroKernelFromWeightedHardy. Source and consumer strict warnings-as-errors, no sorry/admit/axiom/unsafe/native_decide, exact imports and reports, allowed axioms only propext, Classical.choice, Quot.sound. Manual-only new workflow with approved full main candidate matching GITHUB_SHA and checkout, exact source/consumer/environment/contract/donor pins; pinned actions and Mathlib, failure artifacts always uploaded. No historical workflow change. Preserve REDs, original artifacts, and update roadmap. No local native build claim; status STAGED_UNTESTED until strict acceptance.
