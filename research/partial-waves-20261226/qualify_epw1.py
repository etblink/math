"""EPW1 qualifier: the spectrum of the relative SU(2) BFSS Hamiltonian on each of the spaces W_m is [0, oo).

W_m: the gauge-invariant states that satisfy every linear relation between rotations that h_m = (sum_A (x_0A + i x_1A)^2)^m satisfies.
For m >= 1 this is not a rotation sector (statement S7).

Modes (each ends with one marker line BFSS_EPW1_<MODE>_PASS):
  preflight OUT  pins all modules (106 of RIS1, 7 of the candidate, 2 of the contract), the OAI donors and the BW qualifier by Git blob; the 9 new files
                 must equal those at the reviewed and approved commits; lean/ must be the tree RIS1 tested; the RIS1 receipt must have its pinned digest;
                 scans for sorry/admit/native_decide/axiom/implemented_by/extern/unsafe, checks import discipline.
  oai OUT        lake-builds the donor targets and the 57 OAI targets of BW from source, the eight largest modules one at a time first.
  restore OUT    BW's restore mode unchanged: custody-checks the compiled archive of BU run 50520343201 (GREEN) and merges it with the source build
                 (no path in both). Then checks the SHA-256 of the 7 archive modules used.
  build OUT      strict compile of every module; standard axioms only, key roots present, lean/ unchanged. Prints every axiom report. Stock leanchecker
                 replay, except where the compiled file and those of its imports in this list are byte-identical to files that RIS1 replayed in CI (E4).
                 The 9 new modules are always replayed.
  controls OUT   changes one statement in each of three copies; each must fail with exactly one error showing the mismatch. Run after build.

What GREEN qualifies: EPW1_CONTRACT_2026_12_26.md. Nothing about full rotation sectors, odd l, a zero-energy state, SU(N) with N > 2, or physics.
Structure adapted from qualify_ris1.py (GREEN, run 51972620608).
"""


import hashlib, json, re, subprocess, sys, time, zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
R = ROOT / "research"
LEAN = ROOT / "lean"
K = "OAI.MathematicalPhysics.BFSS.Contrib.Kotler."
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = "-DElab.async=false -DautoImplicit=false -DwarningAsError=true"
BIN = ".lake/build/lib/lean/"

# (module, directory below research/, Git blob)
MODULES = [("LineCalc", "invariant-spectrum-20261225/lean", "1d7a6122e268f44d311d57e695ec21d78283053f"),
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
           ("PotentialCalc", "invariant-spectrum-20261225/lean", "05233804107fff6c3325cf5eba60088fddc03046"),
           ("Levels", "invariant-spectrum-20261225/lean", "113d08c16bd1f75c2b52a4d5ba178eb300ccab1e"),
           ("PairLevels", "invariant-spectrum-20261225/lean", "05e5bc37e0cf1a4875da42452f862c3c3f1c5876"),
           ("PhaseCalc", "invariant-spectrum-20261225/lean", "f3f66be9650f94639baed162315fb3f5a084e860"),
           ("PointwiseHamiltonian", "invariant-spectrum-20261225/lean", "4ca6f0e231a014f8c8438460b5d176c534d0cd7b"),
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
           ("FiveCharges", "claim-a-20261223/lean", "23c98e80f0beccd322a39a4b7b354888e20358c1"),
           ("FormSpectrum", "claim-a-20261223/lean", "7267bf50bd3d2dd25963bdf6c6b3093fcd2ecf8f"),
           ("HeavySpectrum", "claim-a-20261223/lean", "58b593f3a86d17e165f1a22a4e1de716420803b7"),
           ("HeavyNonzero", "claim-a-20261223/lean", "c90a5c3f024ab632ebf129448c693954eb4d3081"),
           ("HeavySector", "claim-a-20261223/lean", "597b9cdf0f434f2f0a9b2b5c2539d4b6731b8d06"),
           ("KernelSmoothing", "claim-a-20261223/lean", "e6fa3762223572a7e41741f5ad5e076e1ea43164"),
           ("FiniteCore", "claim-a-20261223/lean", "6715354288a28435105fab56859333a4d97f4e5b"),
           ("ChargeSymbol", "claim-a-20261223/lean", "2885f4c852020ad49f487de16cc09587c0c49d71"),
           ("PairingDerivative", "zero-modes-20261223/lean", "15173b92bc5ec46607697b00da32b62d1aa38644"),
           ("ZeroModeInvariance", "zero-modes-20261223/lean", "868566680eb8e2bc2b3121bd3d2860ac812a61c0"),
           ("Approximation", "claim-a-20261223/lean", "b823d4c1236233271811d46f045e7f8c9cc6ef8e"),
           ("HeavySplit", "claim-a-20261223/lean", "c87a5de04041f738e6f5339beab396cea471c1e6"),
           ("OriginalEigenvectors", "claim-a-20261223/lean", "5b424656601355810ebce8454b9b5ec72a1a5d35"),
           ("PhysicalNonzero", "claim-a-20261223/lean", "50428b80ab91be8bc271f75f6b71314c9af3a6e0"),
           ("PhysicalSpectrum", "claim-a-20261223/lean", "6d02fef933317f8f1b4b10cdce278a87715c74bf"),
           ("MixedAnticommutators", "rwe-crosswalk-20261223/lean", "421ce7846feed5395328ad496f3a1579920be8bc"),
           ("CliffordDimension", "colour-cell-20261223/lean", "1957408b0832f17a7f19330e67ded134a34cb4e8"),
           ("ClosedMultiplet", "colour-cell-20261223/lean", "40a61601a1864f2642315df81199ddf95d1eece1"),
           ("Partners", "claim-a-20261223/lean", "15fe53473056a8ab9dbf8a24cd55a27161d52ae5"),
           ("SingletWitness", "claim-a-20261223/lean", "a0f77e88aa2bb40bc4c56ad2f09369f33fb4fe14"),
           ("CoreHamiltonian", "invariant-spectrum-20261225/lean", "cd337cae9aad1029865b26f46cea5e91a43bfa1e"),
           ("FieldPowers", "invariant-spectrum-20261225/lean", "7945d0739a0313f61be1e921d96a0382058f90f1"),
           ("SeedSum", "invariant-spectrum-20261225/lean", "3aab6d05d31a791cfd9e33827472c5d9a53b8049"),
           ("TreeFunctional", "invariant-spectrum-20261225/lean", "7833ddd415e25f5649a1161fe09c26d69c489a68"),
           ("SingletShells", "claim-a-20261223/lean", "f6e34cdf5d49ff1cff6aa578f4b3a3a861263257"),
           ("SeedWitness", "claim-a-20261223/lean", "b36de77cb6b53a6717714d25c4c3ae68b28236f0"),
           ("Channel", "invariant-spectrum-20261225/lean", "39846fd538f461fedf104867c8ab8595d06e9054"),
           ("RankOne", "invariant-spectrum-20261225/lean", "92c9f1acfc6556b2c915cb2f0008ee50d8b17bd5"),
           ("Transport", "invariant-spectrum-20261225/lean", "45dd1e63155760dd21a64dffde7e339dc7f3be29"),
           ("AnchorLevels", "invariant-spectrum-20261225/lean", "9d83173993329191a28edebfbec4fed36de981b7"),
           ("FilterBound", "invariant-spectrum-20261225/lean", "0c157f7a2ca58200e29952b8228c42863b26cd9e"),
           ("FieldBound", "invariant-spectrum-20261225/lean", "18e1e16fe17ed97208775d13e87dce27c5505b56"),
           ("FilterCalc", "invariant-spectrum-20261225/lean", "f5618f6f9486aafb961c903996b43d3c9aa266cc"),
           ("PointEstimate", "invariant-spectrum-20261225/lean", "4215395c25c7ff9b1d66fabeb4e77ad61f0d2d25"),
           ("ShellMass", "invariant-spectrum-20261225/lean", "708274e7a444fb67c7d4bc9a0f17c685bd57b86b"),
           ("Exponent", "invariant-spectrum-20261225/lean", "995db44558a98ded86f40fba642efabe9e7a4232"),
           ("Cutoff", "invariant-spectrum-20261225/lean", "5cf5915664ca12e11efdd69d5af8ea0d94e0b914"),
           ("Trial", "invariant-spectrum-20261225/lean", "89cf994ef80d9234176025d7ab1d2168b567792c"),
           ("Invariance", "invariant-spectrum-20261225/lean", "0a595295d78c3ddfb906f124367426bbd6b1bd6e"),
           ("ApproxSpectrum", "claim-a-20261223/lean", "18f67ae1a8963942876ec526fb1e2de2ad9d09f6"),
           ("SpectrumCriterion", "claim-a-20261223/lean", "d20c96defc057f8b2e6bb791f81b383c3c7f5fed"),
           ("ValleyAlgebra", "claim-a-20261223/lean", "aadc0a7d9fb08f1b54bc6148264e4c237a8445ac"),
           ("ValleyTrial", "claim-a-20261223/lean", "2af91e70f89b19d44975aec02cadcbbc23f1e72a"),
           ("ValleyDeriv", "claim-a-20261223/lean", "e8273f46153f3f8fb25daddf2b1a37aa10c7f2bf"),
           ("ValleyVector", "claim-a-20261223/lean", "e025463c96c1e9a7fa3266b28bd50aea2d479fe8"),
           ("ValleyCharge", "claim-a-20261223/lean", "c3dbd7ada3d39dc78afd0d28fbb1e2a3ee964154"),
           ("ValleyEstimate", "claim-a-20261223/lean", "f069c8c3463e8ba80498aaeed1c8dd77ff2f08f0"),
           ("ValleyScaling", "claim-a-20261223/lean", "43e3916c28a01b62395754af7a0686abbe4c7852"),
           ("ValleyProfile", "claim-a-20261223/lean", "195904aebe0d132f4c53af669c5894ab276cebfc"),
           ("ValleyNear", "claim-a-20261223/lean", "360aaa12d3f5237208d53c9e8a6b7731f31d6fa9"),
           ("FullSpectrum", "claim-a-20261223/lean", "f2b82a2a448b1c3c7375636042dd522e3d8e5d22"),
           ("SpectrumIff", "claim-a-20261223/lean", "2b5ba98ad6d82654f42916a2d5f04ae2d74068f8"),
           ("InvariantSpectrum", "invariant-spectrum-20261225/lean", "2ef43b8e034fb7d791ca24c49ff29eab8cdd2d08"),
           ("QuarterTurn", "invariant-spectrum-20261225/supplement", "ab9b6f5f0535066af092eea1a80b051c783cd0cb"),
           ("Onto", "invariant-spectrum-20261225/supplement", "1a386761b3be20f70d408f625bb9ccfbfb9d52d5"),
           ("FermionAlgebra", "invariant-spectrum-20261225/supplement", "6a51d931f0f0f391bdcfde17e9d1f7868a6c3849"),
           ("ReducedSpectrum", "invariant-spectrum-20261225/supplement", "1a26c02934f6e26e50a4ff5605279a602cfbd044"),
           ("FullRotations", "invariant-spectrum-20261225/supplement", "cfb2df3b4010575a1df6c647642772df9277020a"),
           ("WholeSpectrum", "invariant-spectrum-20261225/supplement", "e38cf2da112dea3df81a1762e28b9fde8dc0becd"),
           ("ThirtySixPlanes", "invariant-spectrum-20261225/supplement", "3529159adb661b4f886d76ed83237cbc0bbfd68b"),
           ("FarTrial", "partial-waves-20261226/lean", "0bba20df4ef9586706657c9d1eb4a67554b33568"),
           ("Reducing", "partial-waves-20261226/lean", "8f8b19e6cffb68eae1b89193bd3abafcb573e3b6"),
           ("Wave", "partial-waves-20261226/lean", "153730443d29b8f520d9b34ca47536782381e6f7"),
           ("Rotated", "partial-waves-20261226/lean", "132e5792d03960469f4025796991027e21e79008"),
           ("Estimate", "partial-waves-20261226/lean", "59d2bccb2fe142dc859f571cb82cd7cb22a57ab5"),
           ("PartialWaves", "partial-waves-20261226/lean", "460e86a77888c12b4b911c3cfb549bc43cf449c3"),
           ("EvenWaves", "partial-waves-20261226/lean", "9d458b30fd27544fb10aa80bb54accb7766fb733"),
           ("WeightSlice", "partial-waves-20261226/supplement", "780f8596a8943d7f0653e2e62ad117282294fffb"),
           ("WaveStatements", "partial-waves-20261226/gate", "49f8b3c2a0c0d83f250695eb7480331859837229")]
DONORS = [(K + "IBIG1BOriginalSignedCross", "b42291fe0aa5f8b22a31bad19b9de5c775372a71"),
          ("OAI.MathematicalPhysics.BFSS.FermionQuantization", "c6b72d030225c707ef54f5285a18a7a8175ee280"),
          ("OAI.MathematicalPhysics.BFSS.GammaWords", "d12051e70de679f5458dbd456667a32c7b407ce4"),
          (K + "OperatorDependencies.SU2BFSSPhysicalDomainL6G4AOriginalCoreCalculusProbe", "f28dd1e283ce824b406acd15529c2e101c844814"),
          ("OAI.MathematicalPhysics.BFSS.Cutoffs", "7fe937b9af79f4ea7a8f994fa37d510608464c2b"),
          (K + "BFSSP2C0OriginalPauliPotentialBinding", "3a2aa136e97bb907ac0d36a7b1559523f42c4d14"),
          (K + "OperatorDependencies.SU2BFSSG1APairedThetaProbe", "152204ef15a6569534e0503824a697cb9ae8e4ce"),
          (K + "OperatorDependencies.SU2BFSSG4K9DSourcePotentialMultiplierProbe", "cc0f4624239160dc39a7a191a519786e71df6abd"),
          (K + "SpectralMasslessCoreFormIdentity", "3a8dd27bb573e62c8f86b79b83e0ab96f391602a"),
          ("OAI.MathematicalPhysics.BFSS.PotentialBounds", "06afe0a2fa0c6d65439ad15e4e6031f1d43260b7"),
          (K + "SpectralCoreLinearMomentCompactness", "7604eb127156b9772fad48cb0ad04c8fe488e3c9"),
          (K + "P3AuxHardyG18HBD67BHighestSpinorCoreGenerator", "3f2a121742ceef1c8d95caef74b50995868996e7"),
          (K + "P3AuxHardyG18HBD33PairedRotationHaarProjection", "b0038aaaebd99a6217b90d665b4d605fcde74bea"),
          (K + "BFSSCSQF2OriginalCommonSquare", "ca2776b68a78a9306d3143743316bc258b7b889c"),
          (K + "IBIG0AOriginalBosonGram", "382315f9e9442f8506bcbe5b42dbc2bad4e7d86d"),
          (K + "BFSSCSQE0b0WeightedSquareTransport", "97a3ab17b48be14fb13a6fd72cea97f1732e475c"),
          (K + "BFSSMasslessM1bOriginalRealFieldRestrictionConsumer", "fc2994f932cc13bbade9735f74a97390a4ea224d"),
          (K + "BFSSMasslessM1cOriginalCoefficientDifferenceConsumer", "749992dec67bf4bca28ab957890191aeb8c78fb8"),
          (K + "BFSSFixed52PackedSeed", "7ff9eee039928b0beb5bdbb6fb0c80eb86aff209"),
          (K + "BFSSFixed52YukawaAnchor", "aa80ba5ead54432da2fde30692b82b9c751c9641"),
          (K + "P3AuxHardyG18HBD45OrbitalFiniteTurns", "03a26f1cac39c278f741724b2f21f3cc334161fc"),
          (K + "OP2cNonzeroOriginalGaugeVacuum", "a16d3573b737bb4453e42b0b543d63cbbac1cd1b"),
          (K + "OperatorDependencies.SU2BFSSPhysicalDomainL6G6QPairedSourceThetaVacuumProbe", "a896bf332d5179594823cd54353ff3202943d610"),
          (K + "IBIG0B1NativeDetOne", "0b82625932304f9e03f07850cef674689475fc09"),
          (K + "OperatorDependencies.SU2BFSSPhysicalDomainL6G6SOriginalGaugeVacuumIdentificationProbe", "e80146b67a53cabe869e448b1145570eaafff5c0"),
          (K + "P3AuxHardyG18GFermionRotation", "56b0983a51366ca7029a00b237d1ef96b06500d4")]
# compiled modules taken from the archive, SHA-256 of the olean
ARCHIVE = {"diagnostics.BFSSFixed52ExponentialAudit": "779ae3a5a2d7d69ac7d0b26da30a7095a2b7d15aa2b3f80e446dbe0d0c1592b6",
           "diagnostics.BFSSFixed52HaarBridge": "4799af9a89a64ceec85816d290779ff35703e18182d1dd84fba75b789dcfe93a",
           "diagnostics.BFSSFixed52PackedSeedAudit": "df8a035ecdf9c01cbaf98ca6938e0dacda2b9944eb2034370051fcdb1a6164c1",
           "diagnostics.BFSSFixed52SpatialScalarsAudit": "ccd57737c52bf35df32d0757434de5c74c5900ca1954251db142143b163b25f9",
           "diagnostics.Fixed52ExchangeChunks.ActualCoreBinding": "c60e29227c20c35e8500e1962d0244322426d5b0103883fc2c453bfc7e378dba",
           "diagnostics.Fixed52ExchangeChunks.SeedKBinding": "40e202c03c4167f3e864de948300a084362ea0ab9c546ad3b8beb592b70ccce3",
           "diagnostics.BFSSFixed52GlobalAudit": "fa92c0b479a534996cd0e1810305d4a6da0c7c24f9c1feb871eab54941a71855"}
# modules that need 4.6 to 10.3 GB each; built one at a time before the rest (run 51672156549, attempt 1)
HEAVY = [K + m for m in ["BFSSFixed52SeedRecords", "P3AuxHardyG18GFermionRotation", "P3AuxHardyG18HBD66CInfinitesimalNonStarCovariance", "BFSSCSQE0OriginalCoreEnergy", "BFSSLOC6BOriginalHaarGraphTransfer", "BFSSCSQE0aOriginalBasisSelector", "P3AuxHardyG18HBD67BHighestSpinorCoreGenerator", "P3AuxHardyG18HBD64MovingFockDerivative"]]
BW_QUALIFIER_PIN = "490347e76def7ff720565a44223188688db7742e"
KEY_ROOTS = {
    "LineCalc": ["FCP.LineCalc.D2.bilin", "FCP.LineCalc.D2.comp", "FCP.LineCalc.radial", "FCP.LineCalc.fderiv_eq"],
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
    "PotentialCalc": ["FCP.PotentialCalc.V_eq", "FCP.PotentialCalc.V_D2", "FCP.PotentialCalc.euler", "FCP.PotentialCalc.laplace", "FCP.PotentialCalc.gradient", "FCP.PotentialCalc.dt_nonneg", "FCP.PotentialCalc.dt_le"],
    "Levels": ["FCP.Levels.levels", "FCP.Levels.filter_lowest", "FCP.Levels.filter_eval"],
    "PairLevels": ["FCP.PairLevels.levels", "FCP.PairLevels.lowest"],
    "PhaseCalc": ["FCP.PhaseCalc.G_D2", "FCP.PhaseCalc.ρ_bound", "FCP.PhaseCalc.u_D2", "FCP.PhaseCalc.scalar_identity"],
    "PointwiseHamiltonian": ["FCP.PointwiseHamiltonian.averaged_square"],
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
    "FiveCharges": ["FCP.FiveCharges.gamma_entry", "FCP.FiveCharges.five_eqs"],
    "FormSpectrum": ["FCP.FormSpectrum.emb_injective", "FCP.FormSpectrum.eig_iff_seq", "FCP.FormSpectrum.eig_ge", "FCP.FormSpectrum.eig_finite", "FCP.FormSpectrum.eig_complete", "FCP.FormSpectrum.eig_discrete"],
    "HeavySpectrum": ["FCP.HeavySpectrum.emb_compact", "FCP.HeavySpectrum.heavy_orthogonal", "FCP.HeavySpectrum.heavy_positive", "FCP.HeavySpectrum.heavy_eigenvalue_pos", "FCP.HeavySpectrum.embedding_compact", "FCP.HeavySpectrum.heavy_spectrum"],
    "HeavyNonzero": ["FCP.HeavyNonzero.heavy_ne_bot"],
    "HeavySector": ["FCP.HeavySector.inD_iff", "FCP.HeavySector.eigenspace_iff", "FCP.HeavySector.heavy_sector"],
    "KernelSmoothing": ["FCP.KernelSmoothing.smooth_tendsto", "FCP.KernelSmoothing.smooth_equivariant", "FCP.KernelSmoothing.smooth_bound", "FCP.KernelSmoothing.smooth_fderiv"],
    "FiniteCore": ["FCP.FiniteCore.separated_base", "FCP.FiniteCore.exists_smoothed"],
    "ChargeSymbol": ["FCP.ChargeSymbol.commutators", "FCP.ChargeSymbol.exists_symbol"],
    "PairingDerivative": ["FCP.PairingDerivative.pairing_hasDerivAt", "FCP.PairingDerivative.pairing_constant"],
    "ZeroModeInvariance": ["FCP.ZeroModeInvariance.generator_eq", "FCP.ZeroModeInvariance.group_fixed", "FCP.ZeroModeInvariance.zero_mode_graph", "FCP.ZeroModeInvariance.zero_mode_rotation_invariant"],
    "Approximation": ["FCP.Approximation.graph_tendsto_zero", "FCP.Approximation.exists_approximation"],
    "HeavySplit": ["FCP.HeavySplit.split", "FCP.HeavySplit.rot_invariant", "FCP.HeavySplit.heavy_map", "FCP.HeavySplit.heavy_split"],
    "OriginalEigenvectors": ["FCP.OriginalEigenvectors.eig_le", "FCP.OriginalEigenvectors.eig_iff_hamiltonian"],
    "PhysicalNonzero": ["FCP.PhysicalNonzero.physical_ne_bot", "FCP.PhysicalNonzero.physical_infinite"],
    "PhysicalSpectrum": ["FCP.PhysicalSpectrum.eig_eq", "FCP.PhysicalSpectrum.physical_spectrum", "FCP.PhysicalSpectrum.exists_eigenvectors"],
    "MixedAnticommutators": ["FCP.MixedAnticommutators.mixed_of_weighted", "FCP.MixedAnticommutators.mixed_anticommutator"],
    "CliffordDimension": ["FCP.CliffordDimension.two_mul_finrank", "FCP.CliffordDimension.clifford_dvd"],
    "ClosedMultiplet": ["FCP.ClosedMultiplet.closed_mixed_pairing", "FCP.ClosedMultiplet.closed_anticommute", "FCP.ClosedMultiplet.output_mem_domain", "FCP.ClosedMultiplet.eigenspace_dvd"],
    "Partners": ["FCP.Partners.charge_step", "FCP.Partners.partner", "FCP.Partners.partner_light", "FCP.Partners.partner_singlet"],
    "SingletWitness": ["FCP.SingletWitness.repeated", "FCP.SingletWitness.square_eq", "FCP.SingletWitness.five_physical"],
    "CoreHamiltonian": ["FCP.CoreHamiltonian.square_apply", "FCP.CoreHamiltonian.field_apply"],
    "FieldPowers": ["FCP.FieldPowers.field_eq", "FCP.FieldPowers.Z_gauge", "FCP.FieldPowers.Z_plane"],
    "SeedSum": ["FCP.SeedSum.tree_value"],
    "TreeFunctional": ["FCP.TreeFunctional.turned", "FCP.TreeFunctional.pair_even", "FCP.TreeFunctional.pair_odd", "FCP.TreeFunctional.L_tree"],
    "SingletShells": ["FCP.SingletShells.exists_power", "FCP.SingletShells.exists_shell"],
    "SeedWitness": ["FCP.SeedWitness.seed_coordinate", "FCP.SeedWitness.seed_five", "FCP.SeedWitness.planes_of_star", "FCP.SeedWitness.suitable_of"],
    "Channel": ["FCP.Channel.ell_field", "FCP.Channel.ell_seed", "FCP.Channel.channel"],
    "RankOne": ["FCP.RankOne.exists_direction", "FCP.RankOne.rank_one"],
    "Transport": ["FCP.Transport.same_anchor"],
    "AnchorLevels": ["FCP.AnchorLevels.anchor_levels", "FCP.AnchorLevels.z₀_pos", "FCP.AnchorLevels.rank_one_point"],
    "FilterBound": ["FCP.Levels.ladder_lipschitz", "FCP.Levels.filter_defect", "FCP.Levels.filter_lipschitz"],
    "FieldBound": ["FCP.FieldBound.Y_bound", "FCP.FieldBound.pack", "FCP.FieldBound.near"],
    "FilterCalc": ["FCP.FilterCalc.T_calc", "FCP.FilterCalc.ladder_calc", "FCP.FilterCalc.filtered_calc"],
    "PointEstimate": ["FCP.PointEstimate.scalar_bound", "FCP.PointEstimate.estimate"],
    "ShellMass": ["FCP.ShellMass.good_index", "FCP.ShellMass.moment_le", "FCP.ShellMass.mass_lower"],
    "Exponent": ["FCP.Exponent.good_shell", "FCP.Exponent.upper", "FCP.Exponent.lower"],
    "Cutoff": ["FCP.Cutoff.χ_bounds", "FCP.Cutoff.c'_deriv", "FCP.Cutoff.c''_le"],
    "Trial": ["FCP.Trial.Φ_smooth", "FCP.Trial.H_bound", "FCP.Trial.H_zero", "FCP.Trial.trial_ratio", "FCP.Trial.data_of", "FCP.Trial.Data.of_pack"],
    "Invariance": ["FCP.Invariance.average_core_of_planes", "FCP.Invariance.original_data", "FCP.Invariance.Ψ_gauge", "FCP.Invariance.Ψ_plane"],
    "ApproxSpectrum": ["FCP.ApproxSpectrum.surjective_of_bounded_below", "FCP.ApproxSpectrum.square_approx"],
    "SpectrumCriterion": ["FCP.SpectrumCriterion.criterion", "FCP.SpectrumCriterion.hamiltonian_criterion"],
    "ValleyAlgebra": ["FCP.ValleyAlgebra.cond_exp", "FCP.ValleyAlgebra.cond_dot", "FCP.ValleyAlgebra.dot_sq"],
    "ValleyTrial": ["FCP.ValleyTrial.trial_contDiff", "FCP.ValleyTrial.trial_compact"],
    "ValleyDeriv": ["FCP.ValleyTrial.trial_ray", "FCP.ValleyTrial.dcc_transverse"],
    "ValleyVector": ["FCP.ValleyVector.cond_vec", "FCP.ValleyVector.light_vec", "FCP.ValleyVector.vec_norms", "FCP.ValleyVector.vec_contDiff", "FCP.ValleyVector.vec_cov"],
    "ValleyCharge": ["FCP.ValleyCharge.chargeAt_eq", "FCP.ValleyCharge.theta_le", "FCP.ValleyCharge.charge_valley"],
    "ValleyEstimate": ["FCP.ValleyTrial.size_cross", "FCP.ValleyTrial.size_dgg", "FCP.ValleyTrial.trial_charge"],
    "ValleyScaling": ["FCP.ValleyTrial.exp_compare", "FCP.ValleyTrial.integral_compare"],
    "ValleyProfile": ["FCP.ValleyTrial.prof_good", "FCP.ValleyTrial.prof_norms", "FCP.ValleyTrial.prof_cov", "FCP.ValleyTrial.trial_cov"],
    "ValleyNear": ["FCP.ValleyNear.near_all"],
    "FullSpectrum": ["FCP.FullSpectrum.original_near", "FCP.FullSpectrum.main_theorem"],
    "SpectrumIff": ["FCP.SpectrumIff.regular_iff", "FCP.SpectrumIff.main_theorem"],
    "InvariantSpectrum": ["FCP.InvariantSpectrum.square_value", "FCP.InvariantSpectrum.core_point", "FCP.InvariantSpectrum.near_core", "FCP.InvariantSpectrum.main", "FCP.InvariantSpectrum.main_theorem"],
    "QuarterTurn": ["FCP.QuarterTurn.quarter", "FCP.QuarterTurn.commutator_quad", "FCP.QuarterTurn.commutator_quadR", "FCP.QuarterTurn.G_bracket", "FCP.QuarterTurn.S_bracket", "FCP.QuarterTurn.G_disjoint", "FCP.QuarterTurn.S_disjoint", "FCP.QuarterTurn.exp_square"],
    "Onto": ["FCP.Onto.all_of_transitive", "FCP.Onto.exp_G", "FCP.Onto.iso_injective", "FCP.Onto.flipU_conj", "FCP.Onto.det_one", "FCP.Onto.iso_flip", "FCP.Onto.iso_gen", "FCP.Onto.transitive", "FCP.Onto.generate"],
    "FermionAlgebra": ["FCP.FermionAlgebra.K_bracket", "FCP.FermionAlgebra.spin_bracket", "FCP.FermionAlgebra.spin_disjoint", "FCP.FermionAlgebra.fermion_bracket", "FCP.FermionAlgebra.fermion_bracket'", "FCP.FermionAlgebra.fermion_disjoint", "FCP.FermionAlgebra.K_flip", "FCP.FermionAlgebra.fermion_turn", "FCP.FermionAlgebra.fermion_sign"],
    "ReducedSpectrum": ["FCP.ReducedSpectrum.inResolventSet_iff", "FCP.ReducedSpectrum.nonreal", "FCP.ReducedSpectrum.part_selfAdjoint", "FCP.ReducedSpectrum.regularOn_iff_resolvent", "FCP.ReducedSpectrum.spectrum_part", "FCP.ReducedSpectrum.spectrum_onSub", "FCP.ReducedSpectrum.selfAdjoint_onSub"],
    "FullRotations": ["FCP.FullRotations.space_onto", "FCP.FullRotations.full_turn", "FCP.FullRotations.all_planes", "FCP.FullRotations.fixed_iff", "FCP.FullRotations.Hinv_selfAdjoint", "FCP.FullRotations.spectrum_of_main_theorem"],
    "WholeSpectrum": ["FCP.WholeSpectrum.spectrum_eq", "FCP.WholeSpectrum.wrong_range_is_false", "FCP.WholeSpectrum.wrong_level_is_false", "FCP.InvariantSpectrum.main", "FCP.InvariantSpectrum.main_theorem"],
    "ThirtySixPlanes": ["FCP.ThirtySixPlanes.existsUnique_plane", "FCP.ThirtySixPlanes.invariant_iff_planes"],
    "FarTrial": ["FCP.FarTrial.trial_ratio_far", "FCP.FarTrial.far"],
    "Reducing": ["FCP.Reducing.commutes_joint", "FCP.Reducing.not_regular", "FCP.Reducing.commutes_sum", "FCP.Reducing.regular_part"],
    "Wave": ["FCP.Wave.h_deriv_le", "FCP.Wave.exists_pair", "FCP.Wave.sum_lower"],
    "Rotated": ["FCP.Rotated.act_mul", "FCP.Rotated.p_gauge", "FCP.Rotated.mul_invariant"],
    "Estimate": ["FCP.Estimate.exists_turn", "FCP.Estimate.lower", "FCP.Estimate.charge_norm", "FCP.Estimate.mul_sub"],
    "PartialWaves": ["FCP.PartialWaves.act_graph", "FCP.PartialWaves.mem_W", "FCP.PartialWaves.T_commutes", "FCP.PartialWaves.product_mem", "FCP.PartialWaves.not_regular_wave"],
    "EvenWaves": ["FCP.EvenWaves.spectrum_eq", "FCP.EvenWaves.Hwave_selfAdjoint", "FCP.EvenWaves.near", "FCP.EvenWaves.orthogonal", "FCP.EvenWaves.zero_wave"],
    "WeightSlice": ["FCP.WeightSlice.exists_flip", "FCP.WeightSlice.exists_orthogonal", "FCP.WeightSlice.exists_ne_zero", "FCP.WeightSlice.stable_iff"],
    "WaveStatements": ["FCP.WaveStatements.mem_space", "FCP.WaveStatements.mem_fixed", "FCP.WaveStatements.S1", "FCP.WaveStatements.mem_domain", "FCP.WaveStatements.apply", "FCP.WaveStatements.S2", "FCP.WaveStatements.S3", "FCP.WaveStatements.S4", "FCP.WaveStatements.S5", "FCP.WaveStatements.S6", "FCP.WaveStatements.S7"],
}
# Each control changes one statement into a false one. The edited file must fail with exactly one error, and the message must show the mathematical mismatch.
CONTROLS = [("WaveStatements", "zero_excluded", "B (Hwave m u - z • (u : fixed (proj m))) = u) ↔ ¬ (z.im = 0 ∧ 0 ≤ z.re)", "B (Hwave m u - z • (u : fixed (proj m))) = u) ↔ ¬ (z.im = 0 ∧ 0 < z.re)",
             ["error: Type mismatch", "¬(z.im = 0 ∧ 0 ≤ z.re)", "¬(z.im = 0 ∧ 0 < z.re)"]),
            ("Wave", "gradient", "≤ 2 * m * (R ^ 2) ^ m / R := by", "≤ 2 * m * (R ^ 2) ^ m / R ^ 2 := by",
             ["error: unsolved goals", "⊢ R = 1"]),
            ("WaveStatements", "stable", "w ∈ (𝓦 m)) ↔ m = 0 := by", "w ∈ (𝓦 m)) ↔ m = 1 := by",
             ["Did not find an occurrence of the pattern", "  m = 0\n", "m = 1"])]
# E2: the seven reviewed files, and the two files of the approved contract
APPROVED = {"partial-waves-20261226/lean": "d471c8038d54f24004f51f8b831c69bd35a6f833",
            "partial-waves-20261226/supplement": "5aff7fa786e4cbd1cde184cde16d96de09ac8a0b",
            "partial-waves-20261226/gate": "5aff7fa786e4cbd1cde184cde16d96de09ac8a0b"}
# E4: the receipt of RIS1, run 51972620608 (GREEN), artifact 17926437733. The digest is the one GitHub recorded for the artifact.
RIS1_COMMIT = "2f141b8318e673514c80d6c798afbf08441ec2b4"
RIS1_ZIP = "invariant-spectrum-20261225/bfss-ris1-receipt-2f141b8318e673514c80d6c798afbf08441ec2b4-1.zip"
RIS1_ZIP_SHA256 = "7f601d269af86239eea84caf2ec8173f8110bbaddf7fe75c1070245444413784"
NEW = ["FarTrial", "Reducing", "Wave", "Rotated", "Estimate", "PartialWaves", "EvenWaves", "WeightSlice", "WaveStatements"]
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|implemented_by|extern|unsafe|skipKernelTC|ofReduceBool)\b|\+native|^\s*axiom\s", re.M)


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def bw():
    d = R / "computational/python-first-20261124/bfss-physical-implication/local-exact"
    data = (d / "qualify_fixed52_bw.py").read_bytes()
    assert blob(data) == BW_QUALIFIER_PIN, ("BW qualifier changed", blob(data))
    sys.path.insert(0, str(d))
    import qualify_fixed52_bw
    return qualify_fixed52_bw


def replayed():
    """The compiled files that RIS1 replayed in CI: module -> SHA-256. Read from the stored receipt, whose digest is pinned."""
    data = (R / RIS1_ZIP).read_bytes()
    assert sha(data) == RIS1_ZIP_SHA256, "RIS1 receipt changed"
    with zipfile.ZipFile(R / RIS1_ZIP) as z:
        assert z.read("tested-sha.txt").decode().strip() == RIS1_COMMIT and z.read("result.txt").decode().strip() == "BFSS_RIS1_STRICT_PASS"
        table = json.loads(z.read("ris1-summary.json"))["modules"]
        for m, _, pin in MODULES:
            if m not in NEW:
                assert table[m]["source_blob"] == pin and f"replaying {m}" in z.read(f"logs/{m}.replay.log").decode(), m
    return {m: v["olean_sha256"] for m, v in table.items()}


def imports(m, d):
    return re.findall(r"^import (\S+)", (R / d / f"{m}.lean").read_text(), re.M)


def preflight(out):
    tree = lambda c: subprocess.check_output(["git", "rev-parse", f"{c}:lean"], cwd=ROOT, text=True).strip()
    assert tree("HEAD") == tree(RIS1_COMMIT), "lean/ is not the tree that RIS1 tested"
    assert len(replayed()) == 109 and [m for m, d, _ in MODULES if d in APPROVED] == NEW
    names = [m for m, _, _ in MODULES]
    donors = [d for d, _ in DONORS]
    for t in bw().OAI_TARGETS:
        assert (LEAN / (t.replace(".", "/") + ".lean")).is_file(), t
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
            elif imp.startswith("diagnostics."):
                assert imp in ARCHIVE, (m, imp)
            else:
                assert imp == "Mathlib" or imp.startswith("Mathlib."), (m, imp)
        for n in KEY_ROOTS[m]:
            assert re.search(rf"^#print axioms (FCP\.)?({re.escape(n.split('.', 1)[1])}|{re.escape(n.split('.', 2)[2])})$", text, re.M), n
        if d in APPROVED:
            at = subprocess.check_output(["git", "rev-parse", f"{APPROVED[d]}:research/{d}/{m}.lean"], cwd=ROOT, text=True).strip()
            assert at == pin, (m, at)
    (out / "epw1-pins.json").write_text(json.dumps({"modules": MODULES, "donors": DONORS, "archive": ARCHIVE,
                                                      "key_roots": KEY_ROOTS}, indent=1))
    print("BFSS_EPW1_PREFLIGHT_PASS")


def oai(out):
    targets = list(dict.fromkeys([d for d, _ in DONORS] + bw().OAI_TARGETS))
    log = ""
    for group in [[h] for h in HEAVY] + [targets]:
        start = time.time()
        r = subprocess.run(["timeout", "9000s", "lake", "build", *group], cwd=LEAN, capture_output=True, text=True)
        log += f"$ lake build {' '.join(group)}\n{r.stdout}{r.stderr}\n"
        (out / "oai-build.log").write_text(log)
        assert r.returncode == 0, (r.stdout + r.stderr)[-4000:]
        print(f"BUILT {group[0].split('.')[-1] if len(group) == 1 else len(group)} secs={round(time.time() - start)}", flush=True)
    for d in targets:
        assert (LEAN / BIN / (d.replace(".", "/") + ".olean")).is_file(), d
    print("BFSS_EPW1_OAI_PASS")


def restore(out):
    bw().restore(out)
    for m, h in ARCHIVE.items():
        assert sha((out / "root" / (m.replace(".", "/") + ".olean")).read_bytes()) == h, m
        print(f"ARCHIVE {m} {h}")
    print("BFSS_EPW1_RESTORE_PASS")


def build(out):
    obj, logs = out / "olean", out / "logs"
    obj.mkdir(parents=True, exist_ok=True)
    logs.mkdir(exist_ok=True)
    summary = {"modules": {}, "roots": {}}
    earlier, inherited = replayed(), set()
    path = f"{out / 'root'}:$LEAN_PATH:{obj}"
    for m, d, pin in MODULES:
        src = R / d / f"{m}.lean"
        assert blob(src.read_bytes()) == pin, m
        start = time.time()
        cmd = f'LEAN_PATH="{path}" lean -R "{R / d}" {FLAGS} -o "{obj}/{m}.olean" "{src}"'
        c = subprocess.run(["lake", "env", "bash", "-c", cmd], cwd=LEAN, capture_output=True, text=True, timeout=3600)
        (logs / f"{m}.compile.log").write_text(c.stdout + c.stderr)
        assert c.returncode == 0 and (obj / f"{m}.olean").is_file(), (m, (c.stdout + c.stderr)[-3000:])
        digest = sha((obj / f"{m}.olean").read_bytes())
        # E4: identical to the file RIS1 replayed, and so are all modules of this list that it imports
        if m not in NEW and digest == earlier[m] and all(i in inherited for i in imports(m, d) if i in summary["modules"]):
            inherited.add(m)
        else:
            r = subprocess.run(["lake", "env", "bash", "-c", f'LEAN_PATH="{path}" leanchecker -v "{m}"'],
                               cwd=LEAN, capture_output=True, text=True, timeout=3600)
            (logs / f"{m}.replay.log").write_text(r.stdout + r.stderr)
            assert r.returncode == 0 and f"replaying {m}" in r.stdout + r.stderr, (m, (r.stdout + r.stderr)[-3000:])
        text = (c.stdout + c.stderr).replace("\n", " ")
        roots = {n: [x.strip() for x in a.split(",") if x.strip()]
                 for n, a in re.findall(r"^'(\S+)'\s+depends on axioms:\s+\[([^\]]*)\]", c.stdout + c.stderr, re.M)}
        roots.update({n: [] for n in re.findall(r"'([^']+)' does not depend on any axioms", text)})
        for n, ax in roots.items():
            assert set(ax) <= STANDARD, (m, n, ax)
        for n in KEY_ROOTS[m]:
            assert n in roots, (m, n)
        summary["roots"].update(roots)
        summary["modules"][m] = {"source_blob": pin, "olean_sha256": digest, "replay": "inherited from run 51972620608" if m in inherited else "own",
                                 "seconds": round(time.time() - start)}
        for n, ax in sorted(roots.items()):
            print(f"AXIOMS {n}: {', '.join(ax) or 'none'}")
        print(f"MODULE {m} PASS secs={summary['modules'][m]['seconds']} roots={len(roots)} replay={'inherited' if m in inherited else 'own'}", flush=True)
    assert not inherited & set(NEW)
    print(f"REPLAY own={len(MODULES) - len(inherited)} inherited={len(inherited)}")
    subprocess.run(["git", "diff", "--exit-code", "HEAD", "--", "lean"], cwd=ROOT, check=True)
    (out / "epw1-summary.json").write_text(json.dumps(summary, indent=1))
    print("BFSS_EPW1_BUILD_PASS")


def controls(out):
    obj, tmp = out / "olean", out / "controls"
    tmp.mkdir(exist_ok=True)
    for m, name, old, new, messages in CONTROLS:
        d, pin = next((d, pin) for n, d, pin in MODULES if n == m)
        data = (R / d / f"{m}.lean").read_bytes()
        assert blob(data) == pin and (obj / f"{m}.olean").is_file(), m
        text = data.decode()
        assert text.count(old) == 1, (name, old)
        src = tmp / f"Control_{name}.lean"
        src.write_text(text.replace(old, new))
        cmd = f'LEAN_PATH="{out / 'root'}:$LEAN_PATH:{obj}" lean -R "{tmp}" {FLAGS} -o "{tmp}/Control_{name}.olean" "{src}"'
        c = subprocess.run(["lake", "env", "bash", "-c", cmd], cwd=LEAN, capture_output=True, text=True, timeout=3600)
        log = c.stdout + c.stderr
        (out / "logs" / f"Control_{name}.log").write_text(log)
        errors = re.findall(r"^\S*\.lean:\d+:\d+: error: ", log, re.M)
        assert c.returncode != 0 and len(errors) == 1 and all(x in log for x in messages), (name, c.returncode, len(errors), log[-2000:])
        print(f"CONTROL {name} REJECTED as expected", flush=True)
    print("BFSS_EPW1_CONTROLS_PASS")


if __name__ == "__main__":
    mode, out = sys.argv[1], Path(sys.argv[2]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    {"preflight": preflight, "oai": oai, "restore": restore, "build": build, "controls": controls}[mode](out)
