"""FIXED52 BW qualifier: integrated conditional existence (owner option B).

Modes (each ends with one marker line BFSS_FIXED52_BW_<MODE>_PASS):
  preflight OUT  pins the 115 local-exact modules (BV's 83, the native bridge chain, the consumer
                 BFSSFixed52LiteralBoundary) by Git blob, scans for sorry/admit/native_decide/axiom/
                 implemented_by/extern, checks import discipline, and runs BV's preflight (generator
                 pins, archive digest, byte-identical regeneration of the generated data modules).
  oai OUT        lake-builds the 57 OAI source targets (the 5 OAI modules imported by the local chain
                 and the 52 further OAI source modules imported by the BU closure but not contained in it).
  restore OUT    verifies BU run 50520343201 / job 155884079610 / artifact 17327040900 (name, size,
                 provider digest), downloads it, checks every file against bu-final-hashes.json, and
                 builds a merged search root: lake-built OAI + the closure's OAI and diagnostics trees,
                 asserting that no path occurs in both.
  build OUT      compiles the 115 modules sequentially with -DElab.async=false -DautoImplicit=false
                 -DwarningAsError=true against the merged root, replays each with stock leanchecker,
                 requires every #print axioms root to use only propext, Classical.choice, Quot.sound,
                 requires the key roots, and checks the lean tree is unchanged.

What GREEN qualifies: fixed52_conditional_nonzero_kernel. Under the seven O5 identities at
originalFixed52Seed (one common N), the original minimal physical normalized Hamiltonian has a
nonzero normalizable zero-energy vector; also the literal margin and quarter-energy bound.
The O5 identities themselves are hypotheses and are NOT qualified.
"""
import hashlib, json, os, re, shutil, subprocess, sys, tempfile, time, zipfile, stat
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parents[5]
L = ROOT / "research/computational/python-first-20261124/bfss-physical-implication/local-exact"
LEAN = ROOT / "lean"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = "-DElab.async=false -DautoImplicit=false -DwarningAsError=true"
BIN = ".lake/build/lib/lean/"

BU_RUN, BU_ATTEMPT, BU_JOB = 50520343201, 1, 155884079610
BU_SHA = "4a9c037c64ef51f481294a94fe4a1f55a459f233"
BU_ART, BU_SIZE = 17327040900, 1240024073
BU_HASH = "be88ab591dcae427270ee570f88312e7a6c5bda02ed1d45e3f3439d94efccafc"
BU_NAME = f"bfss-fixed52-bu-combined-closure-{BU_SHA}-1"
BU_FILES = 6182

MODULES = [
    ('BFSSFixed52GaussDecay', '50942b9f528fd57554e57c1197b7b81e3a5a7aa8'),
    ('BFSSFixed52ScalarMargin', 'f334657404b35f5dc419dbaec6fb4082655c4a0c'),
    ('BFSSFixed52OrientationMoment', '13060f80c757fcd42a262a39efbd2ccff82e58a2'),
    ('BFSSFixed52SphereLaw', 'b87503a17897f52936cfb6cac5021a071ea3c99d'),
    ('BFSSFixed52GaussianVolume', 'cdd20630b4691635af97f21cc83158bbde08c2a1'),
    ('BFSSFixed52ProfileGradient', '3605a89a8806e0dad7ec93ffb9ae04b59a173e2f'),
    ('BFSSFixed52NativeProfileBinding', '941d2641cc1d80edfcc191ffe703c86e2d71550a'),
    ('BFSSFixed52ProfileSchwartz', '1e894f171dc07e7874aac5aa9e4cd59ec2ff39dc'),
    ('BFSSFixed52WeightedMoments', 'ff71758e8cb2abef6139b1101a597981e0e3fc1b'),
    ('BFSSFixed52Stein', 'a28ca718bcc4ba7377db6b6af2321eb060fa6517'),
    ('BFSSFixed52CorrelatedStein', '1d932b436ee2b53ad4c45c0f1c751e102becfd46'),
    ('BFSSFixed52CovarianceMoments', '6d8c251fc8f681d35236468d5f7855a8b65b4068'),
    ('BFSSFixed52MomentUniqueness', '44bac92481d8d028120b81508a4c741aa5ebfcf4'),
    ('BFSSFixed52GramRecursion', '80d349df49476ae4d8f93c3834188447671ef962'),
    ('BFSSFixed52HaffIdentity', '610802a239f7cf789405733453fb42762741c312'),
    ('BFSSFixed52HaffPowerSum', '9b67ab6e76ec8c739edf7b88f3236f59df3043cc'),
    ('BFSSFixed52PairInverse', '3a65526e2ca433390703a6efc28a4e9cc7b3c0bd'),
    ('BFSSFixed52OrientationSum', 'b69d8b27cf5039f58b8d03a51c4b053b3b5ab174'),
    ('BFSSFixed52MomentChecker', 'a78c092c21b2c13aa77d538d74cd774c87b9f9f5'),
    ('BFSSFixed52OrientationBridge', '1550e272645f07cc572bd2a9683e674f050dc865'),
    ('BFSSFixed52MomentTable', '62e6c2524204fecdf3dd2d5814a97108a4db1f38'),
    ('BFSSFixed52GramInvariants', '2b9cf43e4fbbe686e055a5f08415b21bf50a39d2'),
    ('BFSSFixed52RequestIntegral', '5616ea1da9d650033b4e089cd0b8ac894e26ad32'),
    ('BFSSFixed52RequestCert', '9be5ed163bc8932085ffd265a6756182348203e2'),
    ('BFSSFixed52Assembly', '322be060c55442e5bf880f9a0b9f31932c8a13be'),
    ('BFSSFixed52TrialRows', '9affc5bc8856e63a7c57879f5c7b9c6526cb839f'),
    ('BFSSFixed52TrialAssembly', 'cc9d0f8d4151e40f58b3c1a7557a081d2a40db25'),
    ('BFSSFixed52RequestValues00', '202b8591a50aab15c20a30d8f41bc68f9d9ff291'),
    ('BFSSFixed52RequestValues01', '39c51d7970ccb8f32030cabfcdde07e40da72103'),
    ('BFSSFixed52RequestValues02', 'fa303946a0a03cc9114d8d616dc68683dfb7edda'),
    ('BFSSFixed52RequestValues03', 'e5e3eef13db5f4d1f86f5acd6475e277e72370aa'),
    ('BFSSFixed52RequestValues04', '8223e924df887ae0266975342f0cc17846e3c7fc'),
    ('BFSSFixed52RequestValues05', 'a703eaed5a0f4dfd5caa73b5be1a3959af27dfdc'),
    ('BFSSFixed52RequestValues06', 'b3d6a26a0e4d2b75001e78ec0dbf312dd08a867f'),
    ('BFSSFixed52RequestValues07', '4ffdbe3f01a8aca5cfd6e60baa242c109e28083b'),
    ('BFSSFixed52RequestValues08', '5a5b5d6abf11244c9f674b3616b740ab48231644'),
    ('BFSSFixed52RequestValues09', 'b39acad2a483f7680c4e1e38bdb98d2717793b43'),
    ('BFSSFixed52RequestValues10', '42746534e36847c67d9d6380ccef4df35063963c'),
    ('BFSSFixed52RequestValues11', '1f47605f5e2121b0d7914c1ce5f6c78be18ed3ea'),
    ('BFSSFixed52RequestValues12', '0fc4c923ac6d74640016661f3152c101acb17c2c'),
    ('BFSSFixed52RequestValues13', '3a838eeb5cd37fbc990ff6cb2413cb36c2214469'),
    ('BFSSFixed52RequestValues14', 'b72ea52e10ef1d2e5f3ece8fba968e90c5c5f602'),
    ('BFSSFixed52RequestValues15', 'd990a7e9684122d44cdc9bb98feef5a8cd406bae'),
    ('BFSSFixed52RequestValues16', 'a6639ee6bdb4d5bdebdf6f01d7bce669b85bf1ce'),
    ('BFSSFixed52RequestValues17', '1b340b3eadfa71a2b5fb977625a1a75acbc017c1'),
    ('BFSSFixed52RequestValues18', 'f76abc0e8d8f59551da3ebcfc14978c860f33e54'),
    ('BFSSFixed52RequestValues19', 'f5cb192b1effbed8c19f080db34a241106a14db5'),
    ('BFSSFixed52RequestValues20', 'd25b85f877a949c911ec0ead6ce64b5116099506'),
    ('BFSSFixed52RequestValues21', 'bc3ba787615ce0dddbf73bd3369388a30ea1c4a7'),
    ('BFSSFixed52RequestValues22', '0b545d17a591f157280075a384570cbb67804f6d'),
    ('BFSSFixed52RequestValues23', '7bc920445237f211868136c8b3a0900e86a99b45'),
    ('BFSSFixed52RequestValues24', '7f8e1ab7e24c79f957052b888d7d587cb740e6ff'),
    ('BFSSFixed52RequestValues25', '3f688ae6842647cd8c6eeafd1d5985bd2047b908'),
    ('BFSSFixed52RequestValues26', 'ffd8982f84cbe859285dd0f825b316b94ede895b'),
    ('BFSSFixed52RequestValues27', '2fd41c800ea853d4d5b0bdd569b26ad6dfdba76c'),
    ('BFSSFixed52RequestValues28', '2fd630570d7c575d01b0b3f87fe45230b6c22c9c'),
    ('BFSSFixed52RequestValues29', 'fb20346f81c266f0d3cd001f93bfac3156507cde'),
    ('BFSSFixed52RequestValues30', 'a7bf50c00ecb976c31806723ba67a51c78b9ed0b'),
    ('BFSSFixed52RequestValues31', '11e2b9b1ad8e278ecd863caa50348bf2c741f931'),
    ('BFSSFixed52RequestValues32', 'b0c7f3df1ba993883668ad8b8294881312dc8402'),
    ('BFSSFixed52RequestValues', '495e2ccad167316b0b1b117bb83d939666d6b09c'),
    ('BFSSFixed52TrialContribs', '2044e44df0d724ea61133a7b4694301473bca210'),
    ('BFSSFixed52MassBridge', '160dbd5175d21496a2da05c144c9121a8092fd3a'),
    ('BFSSFixed52KindIntegral', '32f5da8996212ca2d27954b63884b6e8fe6020b3'),
    ('BFSSFixed52GradientKernels', 'c57d024e947224b2f95e81b216e93359d64bc8f5'),
    ('BFSSFixed52KindFamily', '405d85d12571335b6030fd23a85d66440e26b8c4'),
    ('BFSSFixed52KineticExpand', '0b0c19bc1f0bc8d6e8dd1d1240574cf1a2ab8f1d'),
    ('BFSSFixed52PotentialBridge', 'a62cffada8063fedd51e3322a2c33c7dddaedb4d'),
    ('BFSSFixed52HSplit', '84a9054e18d3fcbdd94439df0b6701aa1628768f'),
    ('BFSSFixed52KineticBridge', 'ccfa6b78084b79f04dd9b5283604e5533a1cf370'),
    ('BFSSFixed52HBridge', '3e8c079f36db8173473791ed7ad219d20251a6e7'),
    ('BFSSFixed52ChargeIBP', '2313e73862510660aa6e81849b8b04dc15551f78'),
    ('BFSSFixed52ChargeIBPWeighted', '114a5711217167f2e9b16e98fd58007909fa66c7'),
    ('BFSSFixed52NativeClifford', '05ce13179020906088cfbe968f5d45ce0b40a202'),
    ('BFSSFixed52NativePotential', 'd90c0820d62c406400270459be865ef6d6aa0ab6'),
    ('BFSSFixed52NativeYukawa', '91fa25ab335ba5aa3ee293dc64407d3259407c8a'),
    ('BFSSFixed52NativePotentialBridge', 'a53bf482b3d021439177c3d92e664d3cd79bc0b0'),
    ('BFSSFixed52NativeHBridge', '4d87f4871028dde2c2ede3e0e1c8d8beb3790f7b'),
    ('BFSSFixed52NativeTrialSchwartz', '3d91f5e7c2a62ebe245f273c69b20f895c18bad6'),
    ('BFSSFixed52ASplit', '2bb99220f6e763ae85740fb8ed6470aac2764dcf'),
    ('BFSSFixed52ACommon', '1479243681e7533d3645ae784a2f44612979e52f'),
    ('BFSSFixed52CorrExpand', 'c7dcd354d12e3224f45c227cf8a42d8126b53873'),
    ('BFSSFixed52ACorr', 'de911ceb05d5044e523d09abb4e0da5e1b4e8582'),
    ('BFSSFixed52WeightAlgebra', '8a815cbe178495247a84ca803b71a0b2aca8521a'),
    ('BFSSFixed52ChargeIBPWeightS', '1d8abaf411e46b76032b6ed2f1486f4004fcfcdc'),
    ('BFSSFixed52NativeAOps', 'fa1853909b6162ccbd3d9230914c5021c8eddb71'),
    ('BFSSFixed52NativeABridge', 'f2638360504029fdcfa46dd28a118286e3057668'),
    ('BFSSFixed52NativeAAssembly', '91b0a0c472718bf9bddcb1f77d37780cdb9ae898'),
    ('BFSSFixed52AssemblyHint', '48dcec2453b854c2981cb50a9ea183dd0a863f8c'),
    ('BFSSFixed52TrialSums00', 'da1c08b78a6ef738f1a93824af9ece11c7a404b4'),
    ('BFSSFixed52TrialSums01', '6ab8eef23699522fefc1be5faa39cb5d2a756879'),
    ('BFSSFixed52TrialSums02', '313308976c4f1e50044b6882f9df599caaadeabc'),
    ('BFSSFixed52TrialSums03', '3dc23c8ed3f2d164a86771dc7444edcae9b3be22'),
    ('BFSSFixed52TrialSums04', '950767ff6a8845f78d11a68dfc5b0920b71fc1bc'),
    ('BFSSFixed52TrialSums05', '27b950c259c23ef37cec0d769386b6e387518b37'),
    ('BFSSFixed52TrialSums06', '41ed2a3835689881883e5781729c893839e9bc65'),
    ('BFSSFixed52TrialSums07', '108313aaad388944131e30f1c37f378d7541dd90'),
    ('BFSSFixed52TrialSums08', 'ab40bc2e21f97efd9ff69ae4ba09f4d7f548ea95'),
    ('BFSSFixed52TrialSums09', 'eb358ffae94dd30fdd05eb43966af196acad1d1e'),
    ('BFSSFixed52TrialSums10', '4d37b7cbb67c27390107500f8b50e9475151c336'),
    ('BFSSFixed52TrialSums11', '181456efd9f3df71aba869eb69c3d235fb3597c2'),
    ('BFSSFixed52TrialSums12', '7d06073f692c72a3681a6d0f43292c533d692d2c'),
    ('BFSSFixed52TrialSums13', '491b951b73eb07f14c2648642c0ca8130eaa4a70'),
    ('BFSSFixed52TrialSums14', '4f15c0abeecfd2da91741294b29fb5fedb2e5836'),
    ('BFSSFixed52TrialSums15', '0841dce0b1a573d5375df14125d921b442bff165'),
    ('BFSSFixed52TrialSums16', 'cadf34633a6cf2702c88cb2083a84430af17c06c'),
    ('BFSSFixed52TrialSums17', '8484d54d8a197634af906de3488bb76cd781c026'),
    ('BFSSFixed52TrialSums18', '900fb6d97b5264b02441ee765d1c2b486699d6c2'),
    ('BFSSFixed52TrialSums19', '480a92e0acea2e62e224d797635d92acea8bfb82'),
    ('BFSSFixed52TrialSums20', '2a861cf6e129377a8fae2cbb16eed16c338de3ef'),
    ('BFSSFixed52TrialSums21', '6d3d49a96fcb44a0f1b5b8c8e7f9192c60510971'),
    ('BFSSFixed52TrialSums22', '66995219a17b0238904241d1781fb988210003fd'),
    ('BFSSFixed52TrialMargin', '99749db50a0ad25b41b985ccd3a81a15da38d8da'),
    ('BFSSFixed52NativeLiteralMargin', 'e59b063e36f09fadfda6adee2287c71210a9a698'),
    ('BFSSFixed52LiteralBoundary', 'a38491f4a9d1c4e938883646f38b4986689eb5fa')]

OAI_DIRECT = ['OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52GaussianProfile', 'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52PolynomialCores', 'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSMOLL2G0OriginalPotentialBound', 'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.IBIG1BOriginalSignedCross', 'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG1APairedThetaProbe']
OAI_TARGETS = [
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52AccumulatorMerge',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ActiveRange',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52BlockCheck',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52Bucket0Imag0',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52Bucket0Real7',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ChunkDecoder',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52CompactRows',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ForwardRecords',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52GaugeScalars',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52GaussianProfile',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52H3Covariance',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52H3Trace',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52HilbertMass',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52IntegerGather',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52IntegerResidual',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52OutputBucket',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52PackedPlane',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52PackedSeed',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52PolynomialCores',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52SeedRecords',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52SourcePilot',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52SparseAccumulator',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52SparsePlane',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52SparseSupport',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52SpatialScalars',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52YukawaAnchor',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52YukawaCovariance',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSICDC0OriginalPhysicalCommonDomain',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSLOC5OriginalHilbertWeakGraph',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSLOC6BOriginalHaarGraphTransfer',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSMOLL2G0OriginalPotentialBound',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSMSYPackedCarrier',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSMSYPackedColor',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSRD1AOriginalWeightedRange',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.HPCARTL0B3BR2OriginalSignedWitnessCovariance',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.IBIG0AOriginalBosonGram',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.IBIG1BOriginalSignedCross',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG1APairedThetaProbe',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSG4JExactGaugeDataAssemblyProbe',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSPhysicalDomainL6G7KOriginalSourceFlowExactGaugeImplementationProbe',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSPhysicalDomainL6H5E8YOriginalSU2ExactSourceEulerFactorizationProbe',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxG0B0OriginalReciprocalFullL2AEMultiplication',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18GFermionRotation',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD33PairedRotationHaarProjection',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD35RegulatedGraphLimit',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD46SmoothColumnTurns',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD4PairedThetaConjugation',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD50PointwiseHaarL2',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD51SmoothHaarAverage',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD52PhysicalHaarAverage',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD53SecondChargeJointApproximation',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD56JointGraphHaarEstimate',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD57JointGraphHaarRepresentatives',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD58FixedSecondChargeGraphColumns',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD68DSecondChargeHardyTransfer',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD8OrbitalPlaneIsometry',
    'OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxRADC3OriginalPhysicalWeightedChargeGraph']
DIAGNOSTICS = ["diagnostics.Fixed52ExchangeChunks.WeightedIntegral", "diagnostics.BFSSFixed52CombinedEndpoint"]

KEY_ROOTS = {
    "BFSSFixed52TrialMargin": ["FCP.BFSSFixed52TrialMargin.trial_local_margin"],
    "BFSSFixed52MassBridge": ["FCP.BFSSFixed52MassBridge.gaussian_mass_bridge"],
    "BFSSFixed52NativeTrialSchwartz": ["FCP.BFSSFixed52NativeTrialSchwartz.native_charge_H"],
    "BFSSFixed52NativeAOps": ["FCP.BFSSFixed52NativeAOps.native_charge_ibp_s", "FCP.BFSSFixed52NativeAOps.corrS_eq"],
    "BFSSFixed52NativeAAssembly": ["FCP.BFSSFixed52NativeAAssembly.native_charge_A"],
    "BFSSFixed52NativeLiteralMargin": ["FCP.BFSSFixed52NativeLiteralMargin.literal_margin"],
    "BFSSFixed52LiteralBoundary": ["FCP.BFSSFixed52LiteralBoundary.literalMass_eq_lit",
                                   "FCP.BFSSFixed52LiteralBoundary.literalH_eq_lit",
                                   "FCP.BFSSFixed52LiteralBoundary.literalA_eq_lit",
                                   "FCP.BFSSFixed52LiteralBoundary.literal_margin_seed",
                                   "FCP.BFSSFixed52LiteralBoundary.fixed52_conditional_quarter_energy",
                                   "FCP.BFSSFixed52LiteralBoundary.fixed52_conditional_nonzero_kernel"],
}

FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|implemented_by|extern)\b|^\s*axiom\s", re.M)


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def preflight(out):
    names = [m for m, _ in MODULES]
    assert len(names) == len(set(names)) == 115 and names[-1] == "BFSSFixed52LiteralBoundary"
    for m, pin in MODULES:
        data = (L / f"{m}.lean").read_bytes()
        assert blob(data) == pin, (m, blob(data))
        text = data.decode()
        assert not FORBIDDEN.search(re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)), m
        for imp in re.findall(r"^import (\S+)", text, re.M):
            if imp.startswith("BFSSFixed52"):
                assert imp in names[:names.index(m)], (m, imp)
            elif imp.startswith("diagnostics."):
                assert m == "BFSSFixed52LiteralBoundary" and imp in DIAGNOSTICS, (m, imp)
            elif imp.startswith("OAI."):
                assert imp in OAI_DIRECT, (m, imp)
            else:
                assert imp.startswith("Mathlib"), (m, imp)
    for t in OAI_TARGETS:
        assert (LEAN / (t.replace(".", "/") + ".lean")).is_file(), t
    sys.path.insert(0, str(L))
    import qualify_fixed52_local_margin as bv
    bvmods = dict(bv.MODULES)
    assert all(dict(MODULES)[m] == p for m, p in bvmods.items())
    with tempfile.TemporaryDirectory() as tmp:
        bv.preflight(Path(tmp))
    (out / "bw-pins.json").write_text(json.dumps({"modules": MODULES, "oai_targets": OAI_TARGETS}, indent=1))
    print("BFSS_FIXED52_BW_PREFLIGHT_PASS")


def oai(out):
    log = out / "oai-build.log"
    r = subprocess.run(["timeout", "9000s", "lake", "build", *OAI_TARGETS], cwd=LEAN, capture_output=True, text=True)
    log.write_text(r.stdout + r.stderr)
    assert r.returncode == 0, (r.stdout + r.stderr)[-4000:]
    for t in OAI_TARGETS:
        assert (LEAN / BIN / (t.replace(".", "/") + ".olean")).is_file(), t
    print("BFSS_FIXED52_BW_OAI_PASS")


def api(path):
    hdr = ["-H", "Accept: application/vnd.github+json"]
    if os.environ.get("GH_TOKEN"):
        hdr += ["-H", "Authorization: Bearer " + os.environ["GH_TOKEN"]]
    o = subprocess.check_output(["curl", "--fail", "--silent", "--show-error", "--retry", "3", *hdr,
                                 "https://api.github.com/" + path])
    return json.loads(o)


def restore(out):
    repo = os.environ.get("GITHUB_REPOSITORY", "etblink/math")
    run = api(f"repos/{repo}/actions/runs/{BU_RUN}")
    assert run["head_sha"] == BU_SHA and run["status"] == "completed" and run["conclusion"] == "success"
    jobs = api(f"repos/{repo}/actions/runs/{BU_RUN}/attempts/{BU_ATTEMPT}/jobs?per_page=100")["jobs"]
    job = [j for j in jobs if j["id"] == BU_JOB]
    assert len(job) == 1 and job[0]["conclusion"] == "success"
    a = api(f"repos/{repo}/actions/artifacts/{BU_ART}")
    assert a["name"] == BU_NAME and a["workflow_run"]["id"] == BU_RUN and not a["expired"]
    assert a["size_in_bytes"] == BU_SIZE and a["digest"] == "sha256:" + BU_HASH
    p = out / f"{BU_ART}.zip"
    local = os.environ.get("BW_LOCAL_ARTIFACT")
    if local:
        shutil.copyfile(local, p)
    else:
        hdr = ["-H", "Authorization: Bearer " + os.environ["GH_TOKEN"]] if os.environ.get("GH_TOKEN") else []
        subprocess.run(["curl", "--fail", "--silent", "--show-error", "--location", "--retry", "3",
                        "--max-time", "1800", *hdr, "-H", "Accept: application/vnd.github+json",
                        f"https://api.github.com/repos/{repo}/actions/artifacts/{BU_ART}/zip", "-o", str(p)],
                       check=True)
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 24), b""):
            h.update(chunk)
    assert p.stat().st_size == BU_SIZE and h.hexdigest() == BU_HASH
    bu = out / "bu"
    z = zipfile.ZipFile(p)
    infos = z.infolist()
    assert len(infos) == len({i.filename for i in infos}) == BU_FILES + 1
    hashes = json.loads(z.read("bu-final-hashes.json"))
    assert len(hashes) == BU_FILES
    for i in infos:
        q = PurePosixPath(i.filename)
        assert q.parts and not q.is_absolute() and ".." not in q.parts and not stat.S_ISLNK(i.external_attr >> 16)
        if i.filename == "bu-final-hashes.json":
            continue
        assert i.filename.startswith("compiled/" + BIN) and i.filename.endswith(".olean"), i.filename
        rel = i.filename.removeprefix("compiled/")
        data = z.read(i)
        assert sha(data) == hashes[rel], rel
        dst = bu / rel.removeprefix(BIN)
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(data)
    p.unlink()
    root = out / "root"
    seen = {}
    for base in (LEAN / BIN, bu):
        for sub in ("OAI", "diagnostics"):
            d = base / sub
            if not d.is_dir():
                continue
            for f in d.rglob("*"):
                if f.is_file() and f.suffix in (".olean", ".ilean") or f.name.endswith((".olean.private", ".olean.server")):
                    rel = f.relative_to(base)
                    assert str(rel) not in seen, ("overlap", str(rel), seen.get(str(rel)), str(base))
                    seen[str(rel)] = str(base)
                    t = root / rel
                    t.parent.mkdir(parents=True, exist_ok=True)
                    t.symlink_to(f.resolve())
    for m in DIAGNOSTICS:
        assert (root / (m.replace(".", "/") + ".olean")).exists(), m
    (out / "bw-restoration.json").write_text(json.dumps({"run": BU_RUN, "job": BU_JOB, "artifact": BU_ART,
        "sha256": BU_HASH, "files": BU_FILES, "root_entries": len(seen)}, indent=1))
    print(f"merged root entries: {len(seen)}")
    print("BFSS_FIXED52_BW_RESTORE_PASS")


def build(out, only=None):
    obj = out / "olean"
    logs = out / "logs"
    root = out / "root"
    assert (root / "diagnostics").is_dir()
    obj.mkdir(parents=True, exist_ok=True)
    logs.mkdir(exist_ok=True)
    summary = {"modules": {}, "roots": {}}
    path = f'{root}:$LEAN_PATH:{obj}'
    for m, pin in MODULES:
        if only and m not in only and not (obj / f"{m}.olean").is_file():
            raise SystemExit(f"--only requires prebuilt dependency {m}")
        if only and m not in only:
            continue
        assert blob((L / f"{m}.lean").read_bytes()) == pin, m
        start = time.time()
        cmd = f'LEAN_PATH="{path}" lean -R "{L}" {FLAGS} -o "{obj}/{m}.olean" "{L}/{m}.lean"'
        c = subprocess.run(["lake", "env", "bash", "-c", cmd], cwd=LEAN, capture_output=True, text=True, timeout=5400)
        (logs / f"{m}.compile.log").write_text(c.stdout + c.stderr)
        assert c.returncode == 0 and (obj / f"{m}.olean").is_file(), (m, (c.stdout + c.stderr)[-3000:])
        r = subprocess.run(["lake", "env", "bash", "-c", f'LEAN_PATH="{path}" leanchecker -v "{m}"'],
                           cwd=LEAN, capture_output=True, text=True, timeout=5400)
        (logs / f"{m}.replay.log").write_text(r.stdout + r.stderr)
        assert r.returncode == 0 and f"replaying {m}" in r.stdout + r.stderr, (m, (r.stdout + r.stderr)[-3000:])
        text = (c.stdout + c.stderr).replace("\n", " ")
        roots = {n: [x.strip() for x in a.split(",") if x.strip()]
                 for n, a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)}
        roots.update({n: [] for n in re.findall(r"'([^']+)' does not depend on any axioms", text)})
        for n, ax in roots.items():
            assert set(ax) <= STANDARD, (m, n, ax)
        for n in KEY_ROOTS.get(m, []):
            assert n in roots, (m, n)
        summary["roots"].update(roots)
        summary["modules"][m] = {"source_blob": pin,
                                 "olean_sha256": sha((obj / f"{m}.olean").read_bytes()),
                                 "wall_seconds": round(time.time() - start)}
        print(f"MODULE {m} PASS secs={summary['modules'][m]['wall_seconds']} roots={len(roots)}", flush=True)
    subprocess.run(["git", "diff", "--exit-code", "HEAD", "--", "lean"], cwd=ROOT, check=True)
    summary["key_roots"] = KEY_ROOTS
    (out / "bw-summary.json").write_text(json.dumps(summary, indent=1))
    print("BFSS_FIXED52_BW_BUILD_PASS")


if __name__ == "__main__":
    mode, out = sys.argv[1], Path(sys.argv[2]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    if mode == "build":
        only = set(sys.argv[3].split(",")) if len(sys.argv) > 3 else None
        build(out, only)
    else:
        {"preflight": preflight, "oai": oai, "restore": restore}[mode](out)
