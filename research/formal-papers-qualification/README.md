# FPQ — Formal Papers Qualification

Date: 2026-12-06 Pacific. Owner-authorized isolated research branch from `main` at `209fbeb4930fd06426a9a1d3fec2af142042e7f0`. Status: **FPQ-1T GREEN_QUALIFIED — 69 standalone strict roots; consolidation review.** External sources remain inspected, not independently qualified; no external dependency adoption, no native BFSS module promotion or change to physical claims. The original date and branch below are the research inception. The truth-first charter and external-lemma rule in [AGENTS](../../AGENTS.md) control promotion.

## Source baseline and trust boundary

External repository: [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886), commit `91adefe6461210c45db016e24d90cbff62062886`. The inspected external toolchain is Lean v4.36.0; our baseline is v4.34.1. External manifest blob `e479ef2b019d18bfda3b7efaea7d97f769c189a6`: Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, TauCeti `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, cslib `22b39634cb3dc80d829683ad1f65c5680b722309`, cslib-frontier `3edaa3ebf95cb6efbcf06b44c874b0aa74d90b6c`. Our manifest pins Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` and TauCeti `3bed7e37f3c504a99e8c07e9f309540812a7aa90`. Do not assume compatibility, and do not upgrade the main toolchain.

[Meta/Megatheorem.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Meta/Megatheorem.lean), blob `0179b9b74565586b42d9727f3ed6ba455369400a`, elaborates a private axiom with the precise signature and a public theorem invoking it. A tracked external axiom is still an axiom. An ordinary theorem declaration and absence of direct sorry/axiom text do not establish its transitive closure. The external auditor permits registered megatheorems; our gate allows only propext, Classical.choice, Quot.sound, unless explicitly stated otherwise. Never substitute a source scan for pinned #print axioms and independent consumer evidence.

## Declaration-level donor register

Paths below are relative to PaperLib at the exact pinned commit. Each ordinary declaration is a candidate, not a qualified donor. Links to internal research are typed prospective reuse, not proof dependencies.

| ID | Module / blob | Candidate declarations | Status / target |
|---|---|---|---|
| FPQ-H1 | AlgebraicTopology/Sphere/DivisionHopf.lean / 106b7893dedf4c8babe4a04afd1b968a794fe8bd | PaperLib.AlgebraicTopology.Sphere.euclideanOctonionicHopfMap, octonionicHopfMap_def, surjective_euclideanOctonionicHopfMap, range_euclideanOctonionicHopfFiber | SOURCE_INSPECTED; Gamma9 comparison, only specified fiber directly identified |
| FPQ-H2 | Algebra/Octonion/FanoBasis.lean / e5ba276b78b96d255c8ebdd85d94a157cc778564 | OctonionModule.fanoBasis, tupleLinearEquiv, fanoBasis_mul_anticomm, seven fanoBasis_triple lemmas | SOURCE_INSPECTED; division model over real specialization, compare 64 products |
| FPQ-H3 | Topology/ComplexProjectiveSpace/HopfMap.lean / 88ccb963056b4e334ca742dadd37d980e10aebe3 | TauCeti.ComplexProjectiveSpace.cpOneHomeomorphSphere, hopfSphereMap_eq_iff; HopfMap.norm_hopfVec | SOURCE_INSPECTED; Riemann sphere and complex control |
| FPQ-H4 | Analysis/Octonion/Exponential.lean / 4d0b9bb99991da71bd73dcaa8d385a488cc9ea4c | TauCeti.DivisionOctonionReal.sliceLinearIsometry, exp_sliceEmbed, norm_exp | SOURCE_INSPECTED; complex slices, no global octonion associativity assumption |
| FPQ-S1 | LinearAlgebra/CliffordAlgebra/InnerProduct.lean / b8e6e951c61a943296412ef9b0a9ebdbfeb818d4 | QuadraticForm.ofRealInner; CliffordAlgebra.bivector_orthonormalBasis_mul_ι_add_symm, sandwich_orthonormalBasis_eq | SOURCE_INSPECTED; positive Euclidean Clifford sign, compare literal Spin generators |
| FPQ-A1 | Analysis/UnboundedOperator/Deficiency.lean / a2b3a7d61b0923ee8be7c55ed1e4651a8d81d22e | LinearPMap.adjoint_domain_eq_sup_deficiency, existsUnique_decomp_adjoint_domain, isSelfAdjoint_iff_deficiencyIndex_eq_zero | SOURCE_INSPECTED; dense closed symmetric partial linear operator on complete complex Hilbert space; compare original closed charges |
| FPQ-A2 | Analysis/UnboundedOperator/SelfAdjointExtensions.lean / f9fd19bab77854aae085f10396e588a0ce537d28 | LinearPMap.isSelfAdjoint_ofCayley_of_mem_unitary, ofCayley_cayley, infinite_selfAdjointExtensions_of_deficiencyPlus_ne_bot | SOURCE_INSPECTED; domain and extension audit |
| FPQ-Q1 | LinearAlgebra/QuantumInformation/MajoranaMonomials.lean / 5896bf5a3483870a1b8b600375939aeaa9ecfe1e | QuantumInformation.majoranaBasis, eq_sum_majoranaMonomial, fermionParityOp_conj_majoranaMonomial, isEvenFockOp_iff_trace_odd_zero | SOURCE_INSPECTED; witness completeness/parity, source carrier crosswalk open |
| FPQ-R1 | AlgebraicTopology/Sphere/HopfDegreeObstruction.lean / e40dcb0d2454dc82a9a6e8714a2ba6f6f0ef5e5d | PaperLib.AlgebraicTopology.Sphere.euclideanHopfConstruction_homotopic_comp_degree_obstruction; octonionicHopf_homotopic_comp_degree_obstruction | MEGATHEOREM_DEPENDENT; do not promote |
| FPQ-R2 | NumberTheory/LSeries/RiemannHypothesis.lean / c60b4bb899f5263c7b44dc3fa54db0e6c4714b56 | PaperLib.RiemannZeta.re_eq_half_of_eq_zero; riemannHypothesis_iff_completedRiemannZeta | first is MEGATHEOREM; equivalence is separate candidate; external proof not imported |
| FPQ-G1 | Geometry/SpecialHolonomy/GibbonsHawking.lean / 5308169ba7527b24fbee1f0af6cf547f1f090764 | SpecialHolonomy.hopfMomentMap, hopfConnForm, extDeriv_ghForm_eq_zero_iff_monopole | SOURCE_INSPECTED; complex Hopf in R4 punctured, not S7 principal group action |

Additional search hits not fully inspected: RepresentationTheory/Spin/PureSpinor.lean (fetch disconnected), PinRepresentation.lean, Analysis/Matrix/MajoranaClifford.lean, LinearAlgebra/QuantumInformation/MajoranaSuperoperators.lean. BFSS keyword search yielded unrelated BFS identifiers; no direct BFSS donor identified, not proof of absence.

## Internal knowledge network

- FPQ-H1/H2 -> [ART Gamma9 exact crosswalk](../hopf-persistence/hpcart_transfer_octonion_crosswalk.js), [HPC all-time transfer](../hopf-persistence/HPCART_V0_3_ALL_TIME_TRANSFER_AND_PERSISTENCE_2026_12_04.md), [exotic symmetry boundary](../hopf-persistence/HPC_EXOTIC_SYMMETRY_AND_OCTONION_OBSTRUCTION_2026_12_05.md).
- FPQ-R1/R2/H3 -> [arithmetic Hopf record](../hopf-persistence/arithmetic-hopf/2026-12-04/README.md), [AH5B stop](../hopf-persistence/arithmetic-hopf/2026-12-04/AH5B_LATTICE_SELECTION_OBSTRUCTIONS_AND_DIRECTIONAL_LIMITS_2026_12_04.md). The topological degree question is not the same as lattice shell classification; AH5B not reopened.
- FPQ-Q1 -> [QIT witness completeness](../quantum-information/BFSS_QIT_SCC_SOURCE_EXACT_WITNESS_COMPLETENESS_AUDIT_2026_11_16.md). Preserve original trace central-defect control and historical native Jacobi recursion REDs.
- FPQ-A1/A2/S1 -> [active roadmap](../../BFSS_ACTIVE_ROADMAP.md); no displacement of regulated Hardy and original source gate.
- Network adoption: declaration-level pins and typed links; do not edit the canonical network graph until reviewed for merge.

## Route and promotion contract

FPQ-0: pinned separate checkout and exact declaration axiom receipts (pending); use minimal imports, compare Mathlib/TauCeti APIs, no blanket import. FPQ-1: exact coordinate convention and original carrier crosswalk; all four real/complex/quaternionic/octonionic cases retained. FPQ-2: original unbounded operator domain comparison; no claim of kernel existence. FPQ-3: Majorana parity and gauge invariants; not arbitrary state tomography. FPQ-4: isolate unconditional arithmetic deductions from conditional homotopy premise; independent proof/source verification of obstruction before promotion. In every case preserve failed attempts, hypotheses, non-vacuity and negative controls. No CI activation or native candidate staging without separate reviewed contract.

Current status: source review only; no independent Lean build or #print axioms execution. This record is an intake and not a theorem atlas.

## Continuation checkpoints (December 6 Pacific)

- [FPQ-0A audit and compatibility](FPQ0A_AXIOM_AUDIT_AND_COMPATIBILITY_2026_12_06.md): source audit, explicit old TauCeti API gap, native replay environment blocker; [strict receipt runner](fpq0_axiom_audit.mjs), 10/10 parser fixtures, 23 staged declaration roots including two negative controls. No native axiom receipts.
- [FPQ-1 convention and parity](FPQ1_SOURCE_CONVENTION_AND_PARITY_2026_12_06.md): corrected orthogonal convention; [exact basis replay](fpq1_basis_convention_replay.js); no source-carrier native equivalence.
- [FPQ-1B all-fiber clutching](FPQ1B_ALL_FIBER_CLUTCHING_2026_12_06.md): two explicit smooth charts for all four normed division-algebra cases; unit absolute Euler obstruction for r>=2, nontrivial real line bundle for r=1, explicit octonionic simultaneous-right-multiplication negative control. Classical analytical derivation, not native qualification. Connects FPQ-H1/H2 to HPC-EXOTIC-02 and ART local frame transitions; do not promote to a physical persistence result.

Next decision: execute FPQ-0A in a separate correctly provisioned external checkout when authorized; prioritize donor-independent original-carrier chart and witness adapters over blanket dependency adoption. No active physical-existence gate displaced.

## Original-carrier and observable bridge (FPQ-1C/D)

- [FPQ-1C](FPQ1C_ORIGINAL_GAMMA_CLUTCHING_AND_MARKED_RECOVERY_2026_12_06.md): direct original Gamma9 all-fiber identification and explicit clutching without PaperLib import; marked pointwise Weyl-even matrices recover their base projector, unit double cover and original eigenbundle. Uniform symbol perturbation bound and negative control. [Exact original-array replay](fpq1c_gamma_clutching_replay.mjs): 81 Clifford, 128 block, 891 Gram, 80 chart controls, clutch evaluation determinant +1. Internal analytical evidence only.
- [FPQ-1D](FPQ1D_INTEGRATED_MARKED_POLAR_RECOVERY_2026_12_06.md): actual ART integrated angular readouts differ from pointwise rank-one symbols. The polar factor of the integrated marked data recovers Gamma9 without a separate angular readout; linear inverse-gap perturbation bound. Conditional on existing ART premises, not a native or independently reproduced dynamics theorem. Preserve both routes and compare as a consistency check.
- Next: adversarial ART v0.3 audit, finite noncommuting polar perturbation controls, and narrow candidate contract if warranted. The external native axiom audit is still blocked; no dependency changes or CI dispatch.

## FPQ-1E continuation

- [FPQ-1E conditioning and orthogonal polar error](FPQ1E_ORTHOGONAL_POLAR_ERROR_AND_CONDITIONING_AUDIT_2026_12_06.md): reread ART v0.2/v0.3 bounded compression and full-time fixed-state conditioning; separate inherited transfer premises. Improved sufficient relative polar error from m/10 to m/7, entry error m/336. [Exact noncommuting replay](fpq1e_rectangular_polar_replay.mjs): 10 positive checks, one rank-loss negative control. No native promotion.
- Next decision: review isolated finite-dimensional polar and gap consumer contract; no CI staging or dependency changes without reviewed authorization. FPQ-0A native audit remains blocked.

## FPQ-1F continuation — native polar core draft

- [FPQ-1F candidate contract](FPQ1F_NATIVE_POLAR_CORE_CANDIDATE_CONTRACT_2026_12_06.md): integral-free Sylvester coercivity via a maximizing singular pair; source-reviewed exact pinned Mathlib declarations, four [draft core](native-draft/FPQPolarCore.lean) roots and two [independent draft consumer](native-draft/FPQPolarConsumer.lean) roots. [Exact replay](fpq1f_sylvester_pair_replay.mjs): 8 positive assertions and two negative controls. No Lean/Lake available; no elaboration, qualification or CI.
- Next: reviewed isolated native execution of this narrow candidate, then the factorization/rectangular estimate adapter and spin gap consumer. FPQ-2 reserved for unbounded-operator donors; external FPQ-0A remains outstanding. Canonical main and active BFSS existence route unchanged.

## FPQ-1F R1 — execution packet

- [Execution preflight](FPQ1FR1_EXECUTION_PREFLIGHT_2026_12_06.md): corrected pinned Pythagorean lemma invocation, explicit binders, exact execution candidate `16a831242c62c8454765b5016607b30e37b52517`; [manual runner](qualify_fpq1f.mjs), 3 positive and 12 rejecting pure validator controls, both R1 source scans pass. Native execution not attempted (missing local Lean/Lake/Elan and DNS).
- [Inactive workflow template](native-draft/fpq-1f-r1-manual-workflow.yml) requires reviewed default-branch launcher registration or use local/Codespaces command. No CI run, no main edits, no native promotion. Next: execute exact candidate and inspect all six reports before adapter.

## FPQ-1F R4 GREEN and FPQ-1G R1 candidate

- [FPQ-1F R4 qualification](FPQ1F_R4_GREEN_QUALIFICATION_2026_12_06.md): run 47759311437, native 4/4 and independent consumer 2/2, six allowed axiom reports, exact isolated Mathlib closure. Supersedes previous pending status; all RED history retained.
- [FPQ-1G R1 candidate](native-draft/FPQRectangular.lean) and [independent consumer](native-draft/FPQRectangularConsumer.lean): four residual/decomposition roots and two consumer roots using the qualified FPQ-1F core. Exact blobs ec00a473882c09a96d19d156d5d9bd664193d18b and 377426e00943616346a8040d2fe1596a36915c0e. [Runner](qualify_fpq1g_r1.mjs) blob 04a84cec4d229cb9a2b4074dcc288a79e71c94f4; replays six donor roots, six new roots, all exact controls and pins. Static source scans and parser fixtures pass. Native R1 pending. No full rectangular error estimate or physical theorem claimed. Main untouched; branch-only push gate.

## FPQ-1G R2 GREEN and FPQ-1H R1 candidate

- [FPQ-1G R2 qualification](FPQ1G_R2_GREEN_QUALIFICATION_2026_12_06.md): twelve strict roots, run 47760622033, all allowed axioms. R1 deprecation RED preserved. 
- [FPQ-1H R1 norm core](native-draft/FPQRectangularNorm.lean) and [independent norm consumer](native-draft/FPQRectangularNormConsumer.lean): four norm lemmas and three consumer roots. For supplied isometries J,Q and self-adjoint factors A,B with unit quadratic lower bounds a,b, a+b>0, b>0, and error norm at most delta>=0, prove ||Q-J|| <= sqrt((2 delta/(a+b))^2+(delta/b)^2). Perpendicular bound uses adjoints and coercivity, not an inverse construction; no equal-image premise. Exact source blobs 3234d2774b16d94513f2d16bf7057f2b0488ff5c and f95cd28b4f244fcef7ef26c34beec7f84f6c4863. [Runner](qualify_fpq1h_r1.mjs) blob 8ac181e8d30b4a85d96f3c23ce5eac7ecdc633e1; 12 donor + 7 new roots, same closure/controls. Source scan and parser controls pass; native pending. Positive square root existence, b>=a-delta, threshold specialization and spectral projection/physical transfer remain open. Main unchanged.

## FPQ-1H R1 GREEN and FPQ-1I R1 candidate

- [FPQ-1H R1 qualification](FPQ1H_R1_GREEN_QUALIFICATION_2026_12_06.md): 19 strict roots, run 47761540278, exact independent artifact digest and three-axiom closure. Full rectangular error bound for supplied isometries and quadratic lower bounds.
- [FPQ-1I R1 threshold core](native-draft/FPQPolarThreshold.lean) and [independent consumer](native-draft/FPQPolarThresholdConsumer.lean): perturbed vector lower bound (m-delta)||v|| <= ||Bv||, exact scalar ratios at delta<=m/7, strict ||Q-J||<1/4 under the explicit perturbed quadratic lower-bound hypothesis. Source blobs caa299f3fe38c08844d5f1e8761f8d2211e4d39f and fe3fb5992109624cc7a9a4c579dbd3a92801728c. [Runner](qualify_fpq1i_r1.mjs) blob 1c83193cb8fc92d10952db02fbd64a819b9cb0ee. 19 donor + 3 new roots; static source and parser controls passed; native pending. Quadratic lower bound of B is not deduced from vector norm alone: positivity/spectral bridge and polar existence remain open. Main unchanged.

## FPQ-1I R1 GREEN and FPQ-1J R1 candidate

- [FPQ-1I R1 qualification](FPQ1I_R1_GREEN_QUALIFICATION_2026_12_06.md): 22 strict roots, run 47762600835, independently verified ZIP SHA256 and receipt. Perturbed vector lower bound and strict quarter bound conditional on the perturbed quadratic lower bound.
- [FPQ-1J R1 positive-factor core](native-draft/FPQPositiveFactor.lean) and [independent consumer](native-draft/FPQPositiveFactorConsumer.lean): for self-adjoint positive B in finite dimension, deduce b||x||^2 <= <x,Bx> from b||x|| <= ||Bx|| using Mathlib symmetric spectral theorem, nonnegative eigenvalues and Parseval. Independent consumer removes the explicit perturbed quadratic lower-bound assumption from FPQ-1I, replacing it with positivity of B. Exact source blobs 93984b885b67d7851f0e629b16529d00543de8c5 and a5912515ecbd142a24aa1ace03d30c88f2bbf660. [Runner](qualify_fpq1j_r1.mjs) blob 1f7c0b90984963411f1dcd00545d56a47153bcdc. 22 donor + 2 new roots; static source and parser controls passed, native pending. Polar decomposition existence and Hopf gap still open. Main unchanged.

## FPQ-1J R2 GREEN and FPQ-1K R1 candidate

- [FPQ-1J R2 qualification](FPQ1J_R2_GREEN_QUALIFICATION_2026_12_06.md): 24 strict roots, run 47763989787, independently verified digest and receipt. Positive-factor bridge eliminates the assumed perturbed quadratic lower bound.
- [FPQ-1K R1 square-root core](native-draft/FPQPositiveSqrt.lean) and [independent Gram consumer](native-draft/FPQPositiveSqrtConsumer.lean): construct a positive square root of a finite-dimensional positive operator by spectral diagonalization using nonnegative rank-one operators; consume on N* N to obtain self-adjoint positive B with B²=N* N and ||Bx||=||Nx||. Exact blobs 6a03591a4fc812b24e392a16883cff4f1df7cc43 and ddfb738418724f15dc997a85734d31a4d87b95ae. [Runner](qualify_fpq1k_r1.mjs) blob 265d429d470fc674d3674520318c3a9c9fff7738; 24 donor + 4 new roots, source and validator controls passed, native pending. Invertibility, Q construction, uniqueness and subsequent gap/bundle obligations separate. Main unchanged.

## FPQ-1K R2 GREEN and FPQ-1L R1 candidate

- [FPQ-1K R2 qualification](FPQ1K_R2_GREEN_QUALIFICATION_2026_12_06.md): 28 strict roots, run 47765528864, independently verified SHA256 and receipt. Positive Gram square root and matching pointwise norm.
- [FPQ-1L R1 polar existence core](native-draft/FPQPolarExistence.lean) and [independent consumer](native-draft/FPQPolarExistenceConsumer.lean): construct Q from injectivity of N and bijectivity of B; derive injectivity from the perturbation bound and conclude existence of stable positive polar factors with ||Q-J||<1/4 at delta<=m/7. Exact blobs f6cf94970ebd382c5671fac35222311ee5cc2031 and 45b6f67016618e22a8dfd43fe595c56ced30d167. [Runner](qualify_fpq1l_r1.mjs) blob f32b024ad4c6f5136cf63bdaaba71f021df9ea37; 28 donor + 4 new roots, static source and validator checks passed; native pending. Uniqueness, spectral gap, bundle and physical transfer separate. Main unchanged.

## FPQ-1L R1 GREEN and FPQ-1M R1 candidate

- [FPQ-1L R1 qualification](FPQ1L_R1_GREEN_QUALIFICATION_2026_12_06.md): 32 strict roots, run 47766424402, independently verified SHA256 and receipt. Existence of stable positive polar factors at delta<=m/7.
- [FPQ-1M R1 uniqueness core](native-draft/FPQPolarUniqueness.lean) and [independent consumer](native-draft/FPQPolarUniquenessConsumer.lean): coercive square-root uniqueness via A(A-B)+(A-B)B=A²-B² and qualified Sylvester kernel; cancellation by injective finite-dimensional B; uniqueness of positive Gram factors and rectangular isometries given common square and input lower bound. Exact blobs 77059f56ec1cf34a645e564d6362f9113c3baf9e and 17f7583150f87b2af52c83ed40527fa620c8ee9a. [Runner](qualify_fpq1m_r1.mjs) blob 43bd7e16fc16404d95c1773d0e5869a0b934c2c7; 32 donor + 3 new roots, static source and validator checks passed; native pending. Uniqueness is restricted to coercive input, not rank-deficient polar isometries. Spectral gap, bundle and physical transfer remain separate. Main unchanged.

## FPQ-1M R1 GREEN and FPQ-1N R1 candidate

- [FPQ-1M R1 qualification](FPQ1M_R1_GREEN_QUALIFICATION_2026_12_06.md): 35 strict roots, run 47767341082, independently verified archive SHA256 and receipts. Positive square root and polar isometry uniqueness for coercive input.
- [FPQ-1N R1 gap core](native-draft/FPQGap.lean) and [independent consumer](native-draft/FPQGapConsumer.lean): derive uniform vector lower bound along straight interpolation between an isometric reference H and perturbed K; exclude real eigenvalues from the gap; consume FPQ-1L to construct gapped polar interpolation for a supplied linear readout L of norm at most 4 with L(J) isometric. Exact blobs 7495cefe5c5f940cae068c29da81c28ea6337c2b and 334d54a19e5b2d4d0d3922b9fed3eda13f0b7b34. [Runner](qualify_fpq1n_r1.mjs) blob 3eb9ceedcd72a5e3d8bd1216ff8ad295132357bf; 35 donor + 4 new roots, static source and validator checks passed, native pending. Original Gamma9 readout realization, its norm conversion, self-adjointness, positive spectral projection and Hopf bundle continuity remain open. Main unchanged.

## FPQ-1N R2 GREEN and FPQ-1O R1 candidate

- [FPQ-1N R2 qualification](FPQ1N_R2_GREEN_QUALIFICATION_2026_12_06.md): 39 strict roots, run 47769005375, independently verified SHA256 and receipt. Uniform gap from a bounded linear readout and the qualified polar factorization.
- [FPQ-1O R1 norm-conversion core](native-draft/FPQReadoutNorm.lean) and [independent consumer](native-draft/FPQReadoutNormConsumer.lean): derive operator norm <=4 times normalized Hilbert-Schmidt norm from orthonormal-basis column sum, then derive evaluation-readout norm <=4 for unit u. Independent consumer removes the supplied norm bound in FPQ-1N, replacing it by the exact sixteen-dimensional column-sum identity. Exact blobs 2e4addad8e8ee912ba1bc42414c6fd7ffc63cf9f and fe12f2c54c7156b9568177211855da1b82b27ad9. [Runner](qualify_fpq1o_r1.mjs) blob 53689ae0060f08cf2b3f92139ca17b0b04722cd3; 39 donor + 4 new roots, static source and validator checks passed, native pending. Actual original Gamma9 realization, self-adjointness, spectral projection continuity, bundle and physical transfer remain separate. Main unchanged.

## FPQ-1O R1 GREEN and FPQ-1P R1 candidate

- [FPQ-1O R1 qualification](FPQ1O_R1_GREEN_QUALIFICATION_2026_12_06.md): 43 strict roots, run 47770020217, locally rehashed artifact and verified receipt. Normalized Hilbert-Schmidt readout norm bound.
- [FPQ-1P R1 concrete matrix carrier](native-draft/FPQMatrixCarrier.lean) and [independent consumer](native-draft/FPQMatrixCarrierConsumer.lean): coordinates y(i,j)=T(i,j)/4 in EuclideanSpace R (Fin 16 × Fin 16), realized by ordinary Euclidean matrix action. Exact column identity and sixteen-column norm sum remove the supplied HS identity for this concrete carrier. Core blob 62827b6bc9a7ab7156c44f8de7e86c5234eb794a, consumer 794eda9e4496da9739d281cf9fd03a6a6146f9ad. [Runner](qualify_fpq1p_r1.mjs) blob e5eae8d6170a8ba90abe575517d13827ceca700b; 43 donor + 4 new roots. Static source and validator checks passed; native pending. Original Gamma9 source reviewed at canonical baseline 209fbeb4930fd06426a9a1d3fec2af142042e7f0, file lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2RealGammaProbe.lean blob b9b8192055c70f0d001d7982669b9823c55562ed. Its signed permutation generators must still be matched to the normalized coordinate frame and the symmetric matrix subspace; arbitrary full matrix input does not imply self-adjointness. Spectral projection, bundle and physical transfer separate. Main unchanged.

## FPQ-1P R1 GREEN and FPQ-1Q R1 candidate

- [FPQ-1P R1 qualification](FPQ1P_R1_GREEN_QUALIFICATION_2026_12_06.md): 47 strict roots, run 47771028739, independently rehashed evidence and inspected receipt. Concrete normalized matrix carrier.
- [FPQ-1Q R1 Gamma coordinates](native-draft/FPQGammaCoordinates.lean) and [independent consumer](native-draft/FPQGammaCoordinatesConsumer.lean): canonical signed permutation definitions and integer symmetry certificate copied verbatim from SU2RealGammaProbe.lean, original expanded real cast preserved; new integer Gram certificate and normalized orthonormality, matrix symmetry and realized column equality. Original BFSS source blob b9b8192055c70f0d001d7982669b9823c55562ed and Core alias blob 9882359ced78b0a3bd7e2f057974bd0a031b3e60 pinned; exact source crosswalk checked. Core blob 6ec43c3f7ae02da58eb00d3f0052faa297e097cd, consumer 67820d7cc5cde716cfb0e1e38fe2b1ce872e2539. [Runner](qualify_fpq1q_r1.mjs) blob 4638d19c1f230830f9540e37711c62ff6180a318; 47 donor + 6 new roots. Static source, crosswalk and validator tests passed, native pending. This is a standalone exact source extraction, not a native import of canonical BFSS. Clifford action on unit directions, full frame construction, symmetric subspace, spectral projections and bundle transfer remain open. Main unchanged.

## FPQ-1Q R1 GREEN and FPQ-1R R1 candidate

- [FPQ-1Q R1 qualification](FPQ1Q_R1_GREEN_QUALIFICATION_2026_12_06.md): 53 strict roots, run 47772128737, independently rehashed evidence and inspected receipt. Original Gamma9 tables, aliases and real cast verified, normalized Gram identity established.
- [FPQ-1R R1 Gamma9 frame](native-draft/FPQGammaFrame.lean) and [independent consumer](native-draft/FPQGammaFrameConsumer.lean): construct continuous linear isometric frame J from qualified orthonormal coordinates, exact matrix linear combination and symmetry, independent realized-column equality and J*J=I. Core blob 255c70480d3ba0254a927ddcc51659171ffb719e, consumer f8782dbec314017276784c4bab9a019dd792799a. [Runner](qualify_fpq1r_r1.mjs) blob d4343840a2b58ce7e95ebd31edca96706026a1ce; 53 donor + 6 new roots. Static and validator tests passed; native pending. Clifford square identity, symmetric perturbation carrier, spectral projection continuity and Hopf bundle transfer remain separate; exact source extraction is not native BFSS import. Main unchanged.

## FPQ-1R R1 GREEN and FPQ-1S R1 candidate

- [FPQ-1R R1 qualification](FPQ1R_R1_GREEN_QUALIFICATION_2026_12_06.md): 59 strict roots, run 47773273832, independently rehashed archive and inspected receipt. Continuous isometric Gamma9 frame with symmetric reference matrix.
- [FPQ-1S R1 Clifford square](native-draft/FPQCliffordSquare.lean) and [independent consumer](native-draft/FPQCliffordSquareConsumer.lean): exact canonical Clifford data and expanded original proof checked against pinned source; prove definitional equality to FPQ-1Q Gamma matrices, anticommutation and arbitrary-direction square identity; independent consumer obtains symmetric matrix involution for unit direction. Core blob 02aee833df22eebdad04db85a7251934e55dcd10, consumer 8220f87b00d228a6468e9928d50747c93feb6a01. [Runner](qualify_fpq1s_r1.mjs) blob c52af65e155469648bd13b47c366393773141e43; 59 donor + 4 new roots, static source and crosswalk and validator checks passed; native pending. Matrix action isometry, symmetric perturbation carrier, spectral projection continuity and bundle transfer remain separate. Main unchanged.

## FPQ-1S R2 GREEN and FPQ-1T R1 candidate — first consolidation boundary

- [FPQ-1S R2 qualification](FPQ1S_R2_GREEN_QUALIFICATION_2026_12_06.md): 63 strict roots; run 47775113549; independently rehashed archive and inspected receipt. Exact Clifford square and unit symmetric matrix involution.
- [FPQ-1T R1 concrete gap](native-draft/FPQConcreteGap.lean) and [independent consumer](native-draft/FPQConcreteGapConsumer.lean): actual Euclidean realization is self-adjoint for symmetric coordinates and isometric for unit reference directions; input symmetry is inherited by Q via bijectivity of B; one polar frame yields a uniform positive gap across every unit direction and interpolation time. Core blob 92d5404604380bc3be8194dad51a27129c25ca60, consumer 9aa89c50d4bf01afa42563ee5b5b7ec8dce74386. [Runner](qualify_fpq1t_r1.mjs) blob 11856ed879591ac498b0356bd63f92ebc5ddcc0e; 63 donor + 6 new roots; static and validator checks passed, native pending.
- [Consolidation boundary](FPQ_CONSOLIDATION_BOUNDARY_2026_12_06.md): qualified concrete uniform Gamma9 gap plus bounded release housekeeping; native BFSS import, physical transfer, spectral projection and Hopf bundle obligations separate. Main unchanged.

## FPQ-1T R1 GREEN — mathematical release boundary

[Run 47776638154 qualification](FPQ1T_R1_GREEN_QUALIFICATION_2026_12_06.md) closes the concrete uniform Gamma9 gap under the stated hypotheses. All 23 original evidence ZIPs have been independently rehashed locally, including 15 GREEN and eight RED attempts; all successful axiom reports match their receipts. [Evidence catalogue](FPQ_RELEASE_EVIDENCE_INDEX_20261207.json) records the exact archives and launcher blobs. [Consolidation boundary](FPQ_CONSOLIDATION_BOUNDARY_2026_12_06.md) freezes mathematical expansion. RSKA V5 indexes all roots with scope and RED history. Durable ZIP custody and native network verification are separate archival gate obligations.
