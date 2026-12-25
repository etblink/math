"""CLA6 qualifier: the real spectrum of the original paired SU(2) Hamiltonian is [0, infinity).

Modes (each ends with one marker line BFSS_CLA6_<MODE>_PASS):
  preflight OUT  pins the modules (58 from earlier GREEN gates, rebuilt here, and 13 new) and the OAI donors by Git blob, scans for
                 sorry/admit/native_decide/axiom/implemented_by/extern, checks import discipline.
  oai OUT        lake-builds the donor targets from source.
  build OUT      strict compile, stock leanchecker replay, standard axioms only, key roots present, lean/ unchanged. Prints every axiom report.
  controls OUT   edits a needed ingredient in three ways; each edited file must fail to compile with the expected message. Run after build.

What GREEN qualifies: CLA6_CONTRACT_2026_12_24.md. Nothing about a zero-energy state, no physical claim.
Structure adapted from qualify_cla4.py (GREEN, run 51636320709).
"""

import hashlib, json, re, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
R = ROOT / "research"
LEAN = ROOT / "lean"
K = "OAI.MathematicalPhysics.BFSS.Contrib.Kotler."
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = "-DElab.async=false -DautoImplicit=false -DwarningAsError=true"
BIN = ".lake/build/lib/lean/"

# (module, directory below research/, Git blob)
MODULES = [("MixedAnticommutators", "rwe-crosswalk-20261223/lean", "421ce7846feed5395328ad496f3a1579920be8bc"),
           ("CliffordDimension", "colour-cell-20261223/lean", "1957408b0832f17a7f19330e67ded134a34cb4e8"),
           ("ClosedMultiplet", "colour-cell-20261223/lean", "40a61601a1864f2642315df81199ddf95d1eece1"),
           ("ApproxSpectrum", "claim-a-20261223/lean", "18f67ae1a8963942876ec526fb1e2de2ad9d09f6"),
           ("FrozenInequality", "claim-a-20261223/lean", "209f3b825312f8b6b582f5fb388c533c0312edac"),
           ("FrozenForm", "claim-a-20261223/lean", "346e5ebe4a91b6bc04c410dc642a36bdcb522fe0"),
           ("FrozenSource", "claim-a-20261223/lean", "025d26d7c75e662d22e048d5a624f6b0f630a420"),
           ("RotationMultiplier", "zero-modes-20261223/lean", "c64e78f845cf22ea6ee114e0a362933c00f27942"),
           ("RotationAlgebra", "zero-modes-20261223/lean", "b32780a586cdd3ed0ca2117ddeaf4697d06effc7"),
           ("CoreRotation", "zero-modes-20261223/lean", "eafa8e076c344ab75db6484bbfac7bdd682f0843"),
           ("SliceBound", "claim-a-20261223/lean", "9eed6aac4c848a058ff96de822accbcc58857b15"),
           ("WeightRestriction", "claim-a-20261223/lean", "20baf2ceb8718ef82cf8e4fd69059a37df35f1ca"),
           ("GeneratorRelations", "claim-a-20261223/lean", "c05556568cdbe0ea1dce037e668a513371f78e64"),
           ("CompressionBound", "claim-a-20261223/lean", "2be6fcd83f5623142a17fda0e65c4de6cab7148d"),
           ("TypeBound", "claim-a-20261223/lean", "c552b29c2ff951ff0fece036eb1d2d35443c3f59"),
           ("SliceTypeBound", "claim-a-20261223/lean", "7a29b01dde9f0234552d8753663abf58da9a7251"),
           ("SliceField", "claim-a-20261223/lean", "4c6de43dcbfb9c1bc27673c75f082951bc041846"),
           ("FrameChange", "claim-a-20261223/lean", "c0a35849b104f33965a2d847dd7e735a468e09b5"),
           ("FrameExp", "claim-a-20261223/lean", "842a50bd970e9efea6452d5fb7ccd2b84636e221"),
           ("FrameWeights", "claim-a-20261223/lean", "eb84044467ab227adabbc07bb7fdb3df26d97796"),
           ("FrameSlice", "claim-a-20261223/lean", "0f28015f81542680da3136f8745263dbf9d5480f"),
           ("FrameField", "claim-a-20261223/lean", "822be2cfeed58877d6f25619d78c3943ea730a1e"),
           ("RotationalEnergyBound", "rwe-crosswalk-20261223/lean", "d6db30924e6da802e43e19af58eb065d77f23624"),
           ("RotationalSourceBinding", "rwe-crosswalk-20261223/lean", "81fe17e82aeecf452562131503484ee836ef3854"),
           ("ValleyChart", "claim-a-20261223/lean", "06931cd9bfe76476fd9a774166148fda70df65d3"),
           ("ValleyForm", "claim-a-20261223/lean", "4bb0d51c8d9cefb9ac923b2561ac03224f3e17bb"),
           ("ColourNet", "claim-a-20261223/lean", "853608e31beada15ec278bc0c605c7740f224b29"),
           ("MultiplierSize", "zero-modes-20261223/lean", "8dfcc5cfa57b933a5b4a42500ec629c6f26e4faa"),
           ("CutoffIdentity", "zero-modes-20261223/lean", "d62ede8397af9992ac08fa82d0a49b4238751852"),
           ("CoreEstimate", "zero-modes-20261223/lean", "ddba8385c66c895f034342d0689b2397265583bb"),
           ("AngularCutoff", "claim-a-20261223/lean", "fd1fdb62259f6a6105cd5be0b16c34a4dedf3dbc"),
           ("ColourPartition", "claim-a-20261223/lean", "022f753349da9b8cdc0a1ded60dcdde4f5905834"),
           ("ValleyBound", "claim-a-20261223/lean", "cf1752bca1f37c3fed6a7a1c928b1b1729538275"),
           ("CellBound", "claim-a-20261223/lean", "c1684c116a9fd19453870e3c29a288bbeb88bc99"),
           ("ClassBound", "claim-a-20261223/lean", "c208364474aa39eb61c5f03ed68f0b8a15fc4754"),
           ("TypeStates", "claim-a-20261223/lean", "9a9a122c59945fc4ef90f969f795dca2f0403246"),
           ("ClaimA", "claim-a-20261223/lean", "85729238afe75043ad6bb5db486102a5ea8b7735"),
           ("LowEnergy", "claim-a-20261223/lean", "ca2ff743689048635ae8673deb03b5df814ab088"),
           ("WeakRotation", "zero-modes-20261223/lean", "aadf14e10dcd84afd15d4d430d8663a9228bdb16"),
           ("LocalAngularDomain", "zero-modes-20261223/lean", "609a86bf80fb81e17ed02fddd197c2bd1233f3ed"),
           ("HeavyPositivity", "claim-a-20261223/lean", "fe424a30a8b2bc7605e51f5e80d8d10471fa91a2"),
           ("MixedTypes", "claim-a-20261223/lean", "c6285d63c8c21841dc550f9653e52ef4573aa522"),
           ("HeavySpace", "claim-a-20261223/lean", "0955795cad983970ae06a8f5077cfcf6aab34c35"),
           ("HeavyRaise", "claim-a-20261223/lean", "ccb886b997d213dc47ea5c6e67ea09a7814dce30"),
           ("FormSpectrum", "claim-a-20261223/lean", "7267bf50bd3d2dd25963bdf6c6b3093fcd2ecf8f"),
           ("HeavySpectrum", "claim-a-20261223/lean", "58b593f3a86d17e165f1a22a4e1de716420803b7"),
           ("HeavyNonzero", "claim-a-20261223/lean", "c90a5c3f024ab632ebf129448c693954eb4d3081"),
           ("HeavySector", "claim-a-20261223/lean", "597b9cdf0f434f2f0a9b2b5c2539d4b6731b8d06"),
           ("KernelSmoothing", "claim-a-20261223/lean", "e6fa3762223572a7e41741f5ad5e076e1ea43164"),
           ("FiniteCore", "claim-a-20261223/lean", "6715354288a28435105fab56859333a4d97f4e5b"),
           ("PairingDerivative", "zero-modes-20261223/lean", "15173b92bc5ec46607697b00da32b62d1aa38644"),
           ("ZeroModeInvariance", "zero-modes-20261223/lean", "868566680eb8e2bc2b3121bd3d2860ac812a61c0"),
           ("Approximation", "claim-a-20261223/lean", "b823d4c1236233271811d46f045e7f8c9cc6ef8e"),
           ("HeavySplit", "claim-a-20261223/lean", "c87a5de04041f738e6f5339beab396cea471c1e6"),
           ("OriginalEigenvectors", "claim-a-20261223/lean", "5b424656601355810ebce8454b9b5ec72a1a5d35"),
           ("PhysicalNonzero", "claim-a-20261223/lean", "50428b80ab91be8bc271f75f6b71314c9af3a6e0"),
           ("PhysicalSpectrum", "claim-a-20261223/lean", "6d02fef933317f8f1b4b10cdce278a87715c74bf"),
           ("Partners", "claim-a-20261223/lean", "15fe53473056a8ab9dbf8a24cd55a27161d52ae5"),
           ("SpectrumCriterion", "claim-a-20261223/lean", "d20c96defc057f8b2e6bb791f81b383c3c7f5fed"),
           ("ValleyAlgebra", "claim-a-20261223/lean", "aadc0a7d9fb08f1b54bc6148264e4c237a8445ac"),
           ("ValleyTrial", "claim-a-20261223/lean", "2af91e70f89b19d44975aec02cadcbbc23f1e72a"),
           ("ValleyDeriv", "claim-a-20261223/lean", "e8273f46153f3f8fb25daddf2b1a37aa10c7f2bf"),
           ("FiveCharges", "claim-a-20261223/lean", "23c98e80f0beccd322a39a4b7b354888e20358c1"),
           ("ValleyVector", "claim-a-20261223/lean", "e025463c96c1e9a7fa3266b28bd50aea2d479fe8"),
           ("ValleyCharge", "claim-a-20261223/lean", "c3dbd7ada3d39dc78afd0d28fbb1e2a3ee964154"),
           ("ValleyEstimate", "claim-a-20261223/lean", "f069c8c3463e8ba80498aaeed1c8dd77ff2f08f0"),
           ("ValleyScaling", "claim-a-20261223/lean", "43e3916c28a01b62395754af7a0686abbe4c7852"),
           ("ValleyProfile", "claim-a-20261223/lean", "195904aebe0d132f4c53af669c5894ab276cebfc"),
           ("ValleyNear", "claim-a-20261223/lean", "360aaa12d3f5237208d53c9e8a6b7731f31d6fa9"),
           ("FullSpectrum", "claim-a-20261223/lean", "f2b82a2a448b1c3c7375636042dd522e3d8e5d22"),
           ("SpectrumIff", "claim-a-20261223/lean", "2b5ba98ad6d82654f42916a2d5f04ae2d74068f8")]
DONORS = [(K + "BFSSCSQF2OriginalCommonSquare", "ca2776b68a78a9306d3143743316bc258b7b889c"),
          (K + "BFSSCSQE0b0WeightedSquareTransport", "97a3ab17b48be14fb13a6fd72cea97f1732e475c"),
          (K + "IBIG1BOriginalSignedCross", "b42291fe0aa5f8b22a31bad19b9de5c775372a71"),
          ("OAI.MathematicalPhysics.BFSS.FermionQuantization", "c6b72d030225c707ef54f5285a18a7a8175ee280"),
          ("OAI.MathematicalPhysics.BFSS.GammaWords", "d12051e70de679f5458dbd456667a32c7b407ce4"),
          (K + "OperatorDependencies.SU2BFSSPhysicalDomainL6G4AOriginalCoreCalculusProbe", "f28dd1e283ce824b406acd15529c2e101c844814"),
          ("OAI.MathematicalPhysics.BFSS.Cutoffs", "7fe937b9af79f4ea7a8f994fa37d510608464c2b"),
          (K + "BFSSP2C0OriginalPauliPotentialBinding", "3a2aa136e97bb907ac0d36a7b1559523f42c4d14"),
          (K + "OperatorDependencies.SU2BFSSG1APairedThetaProbe", "152204ef15a6569534e0503824a697cb9ae8e4ce"),
          (K + "SpectralMasslessCoreFormIdentity", "3a8dd27bb573e62c8f86b79b83e0ab96f391602a"),
          ("OAI.MathematicalPhysics.BFSS.PotentialBounds", "06afe0a2fa0c6d65439ad15e4e6031f1d43260b7"),
          (K + "SpectralCoreLinearMomentCompactness", "7604eb127156b9772fad48cb0ad04c8fe488e3c9"),
          (K + "P3AuxHardyG18HBD67BHighestSpinorCoreGenerator", "3f2a121742ceef1c8d95caef74b50995868996e7"),
          (K + "P3AuxHardyG18HBD33PairedRotationHaarProjection", "b0038aaaebd99a6217b90d665b4d605fcde74bea"),
          (K + "IBIG0AOriginalBosonGram", "382315f9e9442f8506bcbe5b42dbc2bad4e7d86d"),
          (K + "OP2cNonzeroOriginalGaugeVacuum", "a16d3573b737bb4453e42b0b543d63cbbac1cd1b"),
          (K + "OperatorDependencies.SU2BFSSPhysicalDomainL6G6QPairedSourceThetaVacuumProbe", "a896bf332d5179594823cd54353ff3202943d610"),
          (K + "IBIG0B1NativeDetOne", "0b82625932304f9e03f07850cef674689475fc09"),
          (K + "OperatorDependencies.SU2BFSSPhysicalDomainL6G6SOriginalGaugeVacuumIdentificationProbe", "e80146b67a53cabe869e448b1145570eaafff5c0")]
KEY_ROOTS = {
    "MixedAnticommutators": ["FCP.MixedAnticommutators.mixed_of_weighted", "FCP.MixedAnticommutators.mixed_anticommutator"],
    "CliffordDimension": ["FCP.CliffordDimension.two_mul_finrank", "FCP.CliffordDimension.clifford_dvd"],
    "ClosedMultiplet": ["FCP.ClosedMultiplet.closed_mixed_pairing", "FCP.ClosedMultiplet.closed_anticommute", "FCP.ClosedMultiplet.output_mem_domain", "FCP.ClosedMultiplet.eigenspace_dvd"],
    "ApproxSpectrum": ["FCP.ApproxSpectrum.surjective_of_bounded_below", "FCP.ApproxSpectrum.square_approx"],
    "FrozenInequality": ["FCP.FrozenInequality.coordinate_bound", "FCP.FrozenInequality.plane_bound", "FCP.FrozenInequality.quad_projection_nonneg", "FCP.FrozenInequality.quad_antisymmetric_bound", "FCP.FrozenInequality.OneBody.P_trace", "FCP.FrozenInequality.fermion_bound"],
    "FrozenForm": ["FCP.FrozenForm.colour_bound", "FCP.FrozenForm.frozen_form_bound"],
    "FrozenSource": ["FCP.FrozenSource.oneBody", "FCP.FrozenSource.oneBody_trace", "FCP.FrozenSource.fermionField_rankOne", "FCP.FrozenSource.paired_structureConstant"],
    "RotationMultiplier": ["FCP.RotationMultiplier.multiplier_first", "FCP.RotationMultiplier.multiplier_second", "FCP.RotationMultiplier.multiplier_other", "FCP.RotationMultiplier.trace_kinetic", "FCP.RotationMultiplier.trace_potential", "FCP.RotationMultiplier.contraction"],
    "RotationAlgebra": ["FCP.RotationAlgebra.rotation_eq_anticommutators", "FCP.RotationAlgebra.rotation_charge", "FCP.RotationAlgebra.rotation_multiplier"],
    "CoreRotation": ["FCP.CoreRotation.core_relations", "FCP.CoreRotation.charge_eq", "FCP.CoreRotation.rotation_eq_charge_anticommutators", "FCP.CoreRotation.rotation_charge_commutator", "FCP.CoreRotation.rotation_multiplier_commutator"],
    "SliceBound": ["FCP.SliceBound.sym_momentum", "FCP.SliceBound.rotation_pairing", "FCP.SliceBound.assembled_bound", "FCP.SliceBound.slice_frozen_bound"],
    "WeightRestriction": ["FCP.WeightRestriction.generated_eq", "FCP.WeightRestriction.intertwiner_eq_zero"],
    "GeneratorRelations": ["FCP.GeneratorRelations.bilin_commutator", "FCP.GeneratorRelations.gen_commutator_ne", "FCP.GeneratorRelations.square_commute", "FCP.GeneratorRelations.fermion_commute"],
    "CompressionBound": ["FCP.CompressionBound.exists_weight_vector", "FCP.CompressionBound.form_bound"],
    "TypeBound": ["FCP.TypeBound.congr_of_eq", "FCP.TypeBound.type_bound"],
    "SliceTypeBound": ["FCP.SliceTypeBound.gen_rotations", "FCP.SliceTypeBound.frozenH_commute", "FCP.SliceTypeBound.frozenH_energy", "FCP.SliceTypeBound.assembled_type_bound", "FCP.SliceTypeBound.slice_type_bound"],
    "SliceField": ["FCP.SliceField.quad_eq_field", "FCP.SliceField.frozenEnergy_type_bound"],
    "FrameChange": ["FCP.FrameChange.relations_space", "FCP.FrameChange.relations_colour", "FCP.FrameChange.gen_space", "FCP.FrameChange.gen_colour"],
    "FrameExp": ["FCP.FrameExp.exp_turn", "FCP.FrameExp.exists_turn"],
    "FrameWeights": ["FCP.FrameWeights.turned_weights"],
    "FrameSlice": ["FCP.FrameSlice.frelations", "FCP.FrameSlice.fgen", "FCP.FrameSlice.frame_bound"],
    "FrameField": ["FCP.FrameField.eps_rotate", "FCP.FrameField.field_valley", "FCP.FrameField.frame_field", "FCP.FrameField.frame_quad", "FCP.FrameField.direction_bound"],
    "RotationalEnergyBound": ["FCP.RotationalEnergyBound.wedge_cauchy", "FCP.RotationalEnergyBound.rotational_bound", "FCP.RotationalEnergyBound.normalForm_card_le_three", "FCP.RotationalEnergyBound.rotational_bound_normalForm", "FCP.RotationalEnergyBound.rotational_bound_three", "FCP.RotationalEnergyBound.rotational_bound_sharp"],
    "RotationalSourceBinding": ["FCP.RotationalSourceBinding.source_potential", "FCP.RotationalSourceBinding.source_rotational_bound"],
    "ValleyChart": ["FCP.ValleyChart.integral_chart", "FCP.ValleyChart.chart_integrable"],
    "ValleyForm": [],
    "ColourNet": ["FCP.ColourNet.V_ge_net", "FCP.ColourNet.exists_net", "FCP.ColourNet.exists_rotation", "FCP.ColourNet.cone_of_ge"],
    "MultiplierSize": ["FCP.MultiplierSize.multiplier_size", "FCP.MultiplierSize.rotationMultiplier_apply", "FCP.MultiplierSize.rotationMultiplier_bound", "FCP.MultiplierSize.rotationMultiplier_symmetric", "FCP.MultiplierSize.rotation_symmetric"],
    "CutoffIdentity": ["FCP.CutoffIdentity.cutoff_identity"],
    "CoreEstimate": ["FCP.CoreEstimate.rotation_apply", "FCP.CoreEstimate.rotation_realCutoff", "FCP.CoreEstimate.cutoff_estimate"],
    "AngularCutoff": ["FCP.AngularCutoff.angular_gram", "FCP.AngularCutoff.rotation_cutoff", "FCP.AngularCutoff.cut_class"],
    "ColourPartition": ["FCP.ColourPartition.gradient_bounded", "FCP.ColourPartition.cell_angular", "FCP.ColourPartition.exists_partition"],
    "ValleyBound": ["FCP.ValleyBound.pointwise", "FCP.ValleyBound.density_bound", "FCP.ValleyBound.coreForm_density", "FCP.ValleyBound.valley_bound"],
    "CellBound": ["FCP.CellBound.field_sub", "FCP.CellBound.cell_bound"],
    "ClassBound": ["FCP.ClassBound.outer_bound", "FCP.ClassBound.cone_bound", "FCP.ClassBound.class_bound"],
    "TypeStates": ["FCP.TypeStates.exists_highest_core", "FCP.TypeStates.level_bound"],
    "ClaimA": ["FCP.ClaimA.claim_a"],
    "LowEnergy": ["FCP.LowEnergy.kin_le", "FCP.LowEnergy.heavy_totallyBounded", "FCP.LowEnergy.no_orthonormal_sequence"],
    "WeakRotation": ["FCP.WeakRotation.radialCutoff_scale_bound", "FCP.WeakRotation.weak_rotation_zero", "FCP.WeakRotation.closedGraph_weak_rotation_zero"],
    "LocalAngularDomain": ["FCP.LocalAngularDomain.closedGraph_cutoff_rotation", "FCP.LocalAngularDomain.bounded_weak_rotation"],
    "HeavyPositivity": ["FCP.HeavyPositivity.heavy_orthogonal", "FCP.HeavyPositivity.heavy_positive"],
    "MixedTypes": ["FCP.MixedTypes.form_nonneg", "FCP.MixedTypes.shifted_nonneg", "FCP.MixedTypes.square_comm", "FCP.MixedTypes.meets_sup"],
    "HeavySpace": ["FCP.HeavySpace.heavy_totallyBounded", "FCP.HeavySpace.good_sup", "FCP.HeavySpace.exists_hamiltonian", "FCP.HeavySpace.heavy_bound"],
    "HeavyRaise": ["FCP.HeavyRaise.raise_minor", "FCP.HeavyRaise.enlarge_minor", "FCP.HeavyRaise.cyclic_meets"],
    "FormSpectrum": ["FCP.FormSpectrum.emb_injective", "FCP.FormSpectrum.eig_iff_seq", "FCP.FormSpectrum.eig_ge", "FCP.FormSpectrum.eig_finite", "FCP.FormSpectrum.eig_complete", "FCP.FormSpectrum.eig_discrete"],
    "HeavySpectrum": ["FCP.HeavySpectrum.emb_compact", "FCP.HeavySpectrum.heavy_orthogonal", "FCP.HeavySpectrum.heavy_positive", "FCP.HeavySpectrum.heavy_eigenvalue_pos", "FCP.HeavySpectrum.embedding_compact", "FCP.HeavySpectrum.heavy_spectrum"],
    "HeavyNonzero": ["FCP.HeavyNonzero.heavy_ne_bot"],
    "HeavySector": ["FCP.HeavySector.inD_iff", "FCP.HeavySector.eigenspace_iff", "FCP.HeavySector.heavy_sector"],
    "KernelSmoothing": ["FCP.KernelSmoothing.smooth_tendsto", "FCP.KernelSmoothing.smooth_equivariant", "FCP.KernelSmoothing.smooth_bound", "FCP.KernelSmoothing.smooth_fderiv"],
    "FiniteCore": ["FCP.FiniteCore.separated_base", "FCP.FiniteCore.exists_smoothed"],
    "PairingDerivative": ["FCP.PairingDerivative.pairing_hasDerivAt", "FCP.PairingDerivative.pairing_constant"],
    "ZeroModeInvariance": ["FCP.ZeroModeInvariance.generator_eq", "FCP.ZeroModeInvariance.group_fixed", "FCP.ZeroModeInvariance.zero_mode_graph", "FCP.ZeroModeInvariance.zero_mode_rotation_invariant"],
    "Approximation": ["FCP.Approximation.graph_tendsto_zero", "FCP.Approximation.exists_approximation"],
    "HeavySplit": ["FCP.HeavySplit.split", "FCP.HeavySplit.rot_invariant", "FCP.HeavySplit.heavy_map", "FCP.HeavySplit.heavy_split"],
    "OriginalEigenvectors": ["FCP.OriginalEigenvectors.eig_le", "FCP.OriginalEigenvectors.eig_iff_hamiltonian"],
    "PhysicalNonzero": ["FCP.PhysicalNonzero.physical_ne_bot", "FCP.PhysicalNonzero.physical_infinite"],
    "PhysicalSpectrum": ["FCP.PhysicalSpectrum.eig_eq", "FCP.PhysicalSpectrum.physical_spectrum", "FCP.PhysicalSpectrum.exists_eigenvectors"],
    "Partners": ["FCP.Partners.charge_step", "FCP.Partners.partner", "FCP.Partners.partner_light", "FCP.Partners.partner_singlet"],
    "SpectrumCriterion": ["FCP.SpectrumCriterion.criterion", "FCP.SpectrumCriterion.hamiltonian_criterion"],
    "ValleyAlgebra": ["FCP.ValleyAlgebra.cond_exp", "FCP.ValleyAlgebra.cond_dot", "FCP.ValleyAlgebra.dot_sq"],
    "ValleyTrial": ["FCP.ValleyTrial.trial_contDiff", "FCP.ValleyTrial.trial_compact"],
    "ValleyDeriv": ["FCP.ValleyTrial.trial_ray", "FCP.ValleyTrial.dcc_transverse"],
    "FiveCharges": ["FCP.FiveCharges.gamma_entry", "FCP.FiveCharges.five_eqs"],
    "ValleyVector": ["FCP.ValleyVector.cond_vec", "FCP.ValleyVector.light_vec", "FCP.ValleyVector.vec_norms", "FCP.ValleyVector.vec_contDiff", "FCP.ValleyVector.vec_cov"],
    "ValleyCharge": ["FCP.ValleyCharge.chargeAt_eq", "FCP.ValleyCharge.theta_le", "FCP.ValleyCharge.charge_valley"],
    "ValleyEstimate": ["FCP.ValleyTrial.size_cross", "FCP.ValleyTrial.size_dgg", "FCP.ValleyTrial.trial_charge"],
    "ValleyScaling": ["FCP.ValleyTrial.exp_compare", "FCP.ValleyTrial.integral_compare"],
    "ValleyProfile": ["FCP.ValleyTrial.prof_good", "FCP.ValleyTrial.prof_norms", "FCP.ValleyTrial.prof_cov", "FCP.ValleyTrial.trial_cov"],
    "ValleyNear": ["FCP.ValleyNear.near_all"],
    "FullSpectrum": ["FCP.FullSpectrum.original_near", "FCP.FullSpectrum.main_theorem"],
    "SpectrumIff": ["FCP.SpectrumIff.regular_iff", "FCP.SpectrumIff.main_theorem"],
}
# Each control edits one ingredient that the proof needs. The edited file must NOT compile, and must fail with the stated message.
CONTROLS = [("SpectrumIff", "boundary", [("(E : ℝ) : Regular H E ↔ E < 0 := by", "(E : ℝ) : Regular H E ↔ E ≤ 0 := by")], "linarith failed to find a contradiction"),
            ("ValleyAlgebra", "fermion_state", [("def X (q : Fin 3 → ℝ) : 𝔸 := (-(I / 2)) •", "def X (q : Fin 3 → ℝ) : 𝔸 := (I / 2) •")], "unsolved goals"),
            ("ValleyCharge", "coupling", [("\n    ((((1 / 2 : ℝ) * (Real.sqrt 2 * FCP", "\n    ((((1 / 2 : ℝ) * (2 * FCP"), ("Fin 16, ((((1 / 2 : ℝ) * (Real.sqrt 2 * FCP", "Fin 16, ((((1 / 2 : ℝ) * (2 * FCP")], "unsolved goals")]
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|implemented_by|extern)\b|^\s*axiom\s", re.M)


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def preflight(out):
    names = [m for m, _, _ in MODULES]
    donors = [d for d, _ in DONORS]
    for d, pin in DONORS:
        assert blob((LEAN / (d.replace(".", "/") + ".lean")).read_bytes()) == pin, d
    for m, d, pin in MODULES:
        data = (R / d / f"{m}.lean").read_bytes()
        assert blob(data) == pin, (m, blob(data))
        text = data.decode()
        assert not FORBIDDEN.search(re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)), m
        for imp in re.findall(r"^import (\S+)", text, re.M):
            if imp in names:
                assert imp in names[:names.index(m)], (m, imp)
            elif imp.startswith("OAI."):
                assert imp in donors, (m, imp)
            else:
                assert imp == "Mathlib" or imp.startswith("Mathlib."), (m, imp)
        for n in KEY_ROOTS[m]:
            assert f"#print axioms {n.split('.', 2)[2]}" in text, n
    (out / "cla6-pins.json").write_text(json.dumps({"modules": MODULES, "donors": DONORS,
                                                      "key_roots": KEY_ROOTS}, indent=1))
    print("BFSS_CLA6_PREFLIGHT_PASS")


def oai(out):
    r = subprocess.run(["timeout", "7200s", "lake", "build", *[d for d, _ in DONORS]], cwd=LEAN,
                       capture_output=True, text=True)
    (out / "oai-build.log").write_text(r.stdout + r.stderr)
    assert r.returncode == 0, (r.stdout + r.stderr)[-4000:]
    for d, _ in DONORS:
        assert (LEAN / BIN / (d.replace(".", "/") + ".olean")).is_file(), d
    print("BFSS_CLA6_OAI_PASS")


def build(out):
    obj, logs = out / "olean", out / "logs"
    obj.mkdir(parents=True, exist_ok=True)
    logs.mkdir(exist_ok=True)
    summary = {"modules": {}, "roots": {}}
    path = f"$LEAN_PATH:{obj}"
    for m, d, pin in MODULES:
        src = R / d / f"{m}.lean"
        assert blob(src.read_bytes()) == pin, m
        start = time.time()
        cmd = f'LEAN_PATH="{path}" lean -R "{R / d}" {FLAGS} -o "{obj}/{m}.olean" "{src}"'
        c = subprocess.run(["lake", "env", "bash", "-c", cmd], cwd=LEAN, capture_output=True, text=True, timeout=3600)
        (logs / f"{m}.compile.log").write_text(c.stdout + c.stderr)
        assert c.returncode == 0 and (obj / f"{m}.olean").is_file(), (m, (c.stdout + c.stderr)[-3000:])
        r = subprocess.run(["lake", "env", "bash", "-c", f'LEAN_PATH="{path}" leanchecker -v "{m}"'],
                           cwd=LEAN, capture_output=True, text=True, timeout=3600)
        (logs / f"{m}.replay.log").write_text(r.stdout + r.stderr)
        assert r.returncode == 0 and f"replaying {m}" in r.stdout + r.stderr, (m, (r.stdout + r.stderr)[-3000:])
        text = (c.stdout + c.stderr).replace("\n", " ")
        roots = {n: [x.strip() for x in a.split(",") if x.strip()]
                 for n, a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)}
        roots.update({n: [] for n in re.findall(r"'([^']+)' does not depend on any axioms", text)})
        for n, ax in roots.items():
            assert set(ax) <= STANDARD, (m, n, ax)
        for n in KEY_ROOTS[m]:
            assert n in roots, (m, n)
        summary["roots"].update(roots)
        summary["modules"][m] = {"source_blob": pin, "olean_sha256": sha((obj / f"{m}.olean").read_bytes()),
                                 "seconds": round(time.time() - start)}
        for n, ax in sorted(roots.items()):
            print(f"AXIOMS {n}: {', '.join(ax) or 'none'}")
        print(f"MODULE {m} PASS secs={summary['modules'][m]['seconds']} roots={len(roots)}", flush=True)
    subprocess.run(["git", "diff", "--exit-code", "HEAD", "--", "lean"], cwd=ROOT, check=True)
    (out / "cla6-summary.json").write_text(json.dumps(summary, indent=1))
    print("BFSS_CLA6_BUILD_PASS")


def controls(out):
    obj, tmp = out / "olean", out / "controls"
    tmp.mkdir(exist_ok=True)
    for m, name, edits, message in CONTROLS:
        d, pin = next((d, pin) for n, d, pin in MODULES if n == m)
        data = (R / d / f"{m}.lean").read_bytes()
        assert blob(data) == pin and (obj / f"{m}.olean").is_file(), m
        text = data.decode()
        for old, new in edits:
            assert text.count(old) == 1, (name, old)
            text = text.replace(old, new)
        src = tmp / f"Control_{name}.lean"
        src.write_text(text)
        cmd = f'LEAN_PATH="$LEAN_PATH:{obj}" lean -R "{tmp}" {FLAGS} -o "{tmp}/Control_{name}.olean" "{src}"'
        c = subprocess.run(["lake", "env", "bash", "-c", cmd], cwd=LEAN, capture_output=True, text=True, timeout=3600)
        log = c.stdout + c.stderr
        (out / "logs" / f"Control_{name}.log").write_text(log)
        assert c.returncode != 0 and message in log and "unknown module" not in log, (name, c.returncode, log[-2000:])
        print(f"CONTROL {name} REJECTED as expected", flush=True)
    print("BFSS_CLA6_CONTROLS_PASS")


if __name__ == "__main__":
    mode, out = sys.argv[1], Path(sys.argv[2]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    {"preflight": preflight, "oai": oai, "build": build, "controls": controls}[mode](out)
