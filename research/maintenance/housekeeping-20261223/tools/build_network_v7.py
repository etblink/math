#!/usr/bin/env python3
"""Generate rska-pilot/network-v7.json: FIXED52-AS to ZMI1, the frontier after them, and donors the frontier has not cited.

Runs, commits, receipts, pins and RED histories come from the ledger and Git. Titles, scopes, relations and the frontier are editorial.
No status is invented: INTEGRATED_STRICT is used only where a GREEN receipt exists at the baseline. Usage: build_network_v7.py DATA_DIR [BASELINE_COMMIT]. The default baseline is the audited commit.
"""
import json
import re
import subprocess
import sys
from pathlib import Path

data = Path(sys.argv[1])
ROOT = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
ledger = json.loads((data / "QUALIFICATION_LEDGER.json").read_text())
base = sys.argv[2] if len(sys.argv) > 2 else ledger["audited_commit"]
bind = {r["run"]: r for r in json.loads((data / "SOURCE_BINDINGS.json").read_text())["rows"]}
prov = json.loads((data / "PROVIDER_RUNS_SINCE_2026_11_27.json").read_text())
runs = {r[0]: dict(zip(prov["columns"], r)) for r in prov["rows"]}
tree = {l.split("\t")[1]: l.split()[2] for l in subprocess.check_output(["git", "ls-tree", "-r", base, "--", "lean/OAI/MathematicalPhysics/BFSS", "lean/diagnostics", ".github/workflows", "research", "contributions"], cwd=ROOT, text=True).splitlines()}
PI = "research/computational/python-first-20261124/bfss-physical-implication/"
first = {}
for line in open(data / "QUALIFIED_DECLARATION_INDEX.tsv"):
    if not line.startswith("#") and line.count("\t") == 3:
        n, r, _, _ = line.rstrip("\n").split("\t")
        if r.isdigit():
            first.setdefault(int(r), []).append(n)

# id: (run, title, scope, prerequisites, roots kept by hand because the job log does not print axiom reports)
G = {
 "PE-FIXED52-AS": (48917976836, "Sparse extension of injective colour sectors", "Zero extension including off-image occupations and exact record-list assembly. No literal seed binding.", ["PE-FIXED52-AR"], []),
 "PE-FIXED52-AT": (49057190110, "Executable plane-01 emitter", "Computable encoder and layout with exact maximal-width emission. Finite source records only.", ["PE-FIXED52-AS"], []),
 "PE-FIXED52-AU": (49062219424, "Bounded source-block binding", "Emitted records equal the source for a bounded block. Not global.", ["PE-FIXED52-AT"], []),
 "PE-FIXED52-AV": (49091654093, "Source-group composition pilot", "One group of eight blocks and the conditional global assembly bridge.", ["PE-FIXED52-AU"], []),
 "PE-FIXED52-AW": (49152127487, "Full plane-01 partition shards", "All 72 groups, 256 blocks, 19,136 records. Assembly is AX.", ["PE-FIXED52-AV"], []),
 "PE-FIXED52-AX": (49212071198, "Literal plane-01 cancellation", "literal_plane01_zero for the frozen seed over all blocks.", ["PE-FIXED52-AW"], []),
 "PE-FIXED52-AY": (49348178703, "Signed exchange criterion", "Conditional exchange from plane 01 to plane 02.", ["PE-FIXED52-AX"], []),
 "PE-FIXED52-AZ": (49462303135, "Exchange record binding pilot", "Bounded pilot of the exchange orbits.", ["PE-FIXED52-AY"], []),
 "PE-FIXED52-BA": (49647856632, "Exchange shards", "All exchange shards; Shard1 recovered in R3.", ["PE-FIXED52-AZ"], []),
 "PE-FIXED52-BB": (49663197362, "Literal two-plane cancellation", "literal_two_planes_zero for the frozen seed.", ["PE-FIXED52-BA"], []),
 "PE-FIXED52-BC": (49668732076, "Native annihilation by colour generators 1 and 2", "Nonzero native fibre annihilated by the two generators. No physical membership.", ["PE-FIXED52-BB"], []),
 "PE-FIXED52-BD": (49746836518, "Seed fixed by the whole gauge group", "Fermion fibre statement for every SU(2) element. Not the full trial.", ["PE-FIXED52-BC"], []),
 "PE-FIXED52-BE": (49907672429, "Normalized seed fixedness and K transport", "originalSeed_actualGauge_fixed and originalTrialK_actualGauge_forward.", ["PE-FIXED52-BD"], []),
 "PE-FIXED52-BF": (49936422439, "Ordered colour square contraction", "Generic double contraction under explicit orthogonality hypotheses.", ["PE-FIXED52-BE"], []),
 "PE-FIXED52-BG": (49965369355, "H3 colour tensor rotation", "Coefficient rotation of the ordered H3 tensor.", ["PE-FIXED52-BF"], []),
 "PE-FIXED52-BH": (49979951873, "Ordered H3 binding", "Ordered three-operator contraction without commuting the operators.", ["PE-FIXED52-BG"], []),
 "PE-FIXED52-BI": (49991489386, "Actual cores transform under the gauge group", "originalSeedCore_actualGauge_forward for every family and power.", ["PE-FIXED52-BH"], []),
 "PE-FIXED52-BJ": (50002622367, "Gaussian profile gauge invariance", "Exact normalized sphere measure and profile invariance.", ["PE-FIXED52-BI"], []),
 "PE-FIXED52-BK": (50018021510, "Trial lies in the physical space", "original_fixed52_physical and the normalized physical unit. No domain or energy statement.", ["PE-FIXED52-BJ", "PE-FIXED52-AL"], []),
 "PE-FIXED52-BL": (50036607985, "Domain adapter from weak pairing", "Conditional adapter from a weak pair to the native charge domain.", ["PE-FIXED52-BK"], []),
 "PE-FIXED52-BM": (50121810905, "Derivative of the averaged Gaussian profile", "C1 profile, exact derivative and bound.", ["PE-FIXED52-BL"], []),
 "PE-FIXED52-BN": (50141147348, "Polynomial and trial derivatives", "originalGaussianTrial_contDiff_one for arbitrary algebra data and seed.", ["PE-FIXED52-BM"], []),
 "PE-FIXED52-BO": (50181268726, "Trial and derivative integrability", "Derivative and quadratic radial multiplier in L2.", ["PE-FIXED52-BN"], []),
 "PE-FIXED52-BP": (50265481162, "Ordinary charge output in L2", "Ordinary charge fields and their L2 representatives. No closed-domain claim.", ["PE-FIXED52-BO"], []),
 "PE-FIXED52-BQ": (50324901736, "Trial in the native charge-form domain", "normalized_fixed52_native_unit. Form domain, not the Hamiltonian operator domain.", ["PE-FIXED52-BP", "PE-FIXED52-BK"], []),
 "PE-FIXED52-BR": (50346457008, "Native energy as an exact quotient", "Charge outputs and the normalized energy quotient. No number.", ["PE-FIXED52-BQ"], []),
 "PE-FIXED52-BS": (50374232342, "Regulated weighted graph of the trial", "Exact weighted graph and domain for every positive regulator.", ["PE-FIXED52-BR"], []),
 "PE-FIXED52-BT": (50391328310, "Exact weighted integrals and margin equivalence", "Ratio threshold at regulator 1/4 is equivalent to 25M > 66(A+H/16). No margin proved.", ["PE-FIXED52-BS"], []),
 "PE-FIXED52-BU": (50520343201, "Conditional nonzero kernel from the scalar margin", "quarter_margin_nonzero_kernel: the literal margin implies a nonzero native zero-energy vector. The margin is a hypothesis.", ["PE-FIXED52-BT", "PE-FIXED52-AL", "PE-G18HBD68E"], []),
 "PE-FIXED52-BV": (50566577644, "Local margin of the frozen rows", "trial_local_margin for the LOCAL integral objects. Identification with the literal integrals is separate.", [], ["trial_local_margin"]),
 "PE-FIXED52-BW": (50716249847, "Conditional existence from the seven O5 identities", "fixed52_conditional_nonzero_kernel. The seven O5 family identities at originalFixed52Seed remain hypotheses; they hold at A+C level only.", ["PE-FIXED52-BU", "PE-FIXED52-BV"], ["FCP.BFSSFixed52LiteralBoundary.fixed52_conditional_nonzero_kernel"]),
 "PE-FIXED52-BX": (50978201610, "Weakest endpoint: no condition on literalH", "aux_margin_nonzero_kernel and the rational form 66 A < 25 M. The inequality is a hypothesis.", ["PE-FIXED52-BU"], ["FCP.BFSSFixed52AuxMarginEndpoint.aux_margin_nonzero_kernel", "FCP.BFSSFixed52AuxMarginEndpoint.aux_rational_margin_nonzero_kernel"]),
 "PE-FIXED52-BY": (51232966025, "The invariant fermion space is exactly the seed line", "Uniqueness of a fermion vector under eight star planes and colour generators 1, 2. Not uniqueness of a ground state.", ["PE-FIXED52-BE"], ["FCP.NativeSeedCharacterization.invariantSubspace_eq_span", "FCP.NativeSeedCharacterization.finrank_invariantSubspace", "FCP.NativeSeedCharacterization.groupInv_iff_mem_span"]),
 "QIT-W0C2B3": (51220489437, "Original skew-K Lie bracket", "[K(A),K(B)] = K(AB-BA) for skew A on the original Fock carrier. Closes the W0C2B2 obligation by a different route; the W0C2B2 R1 and R2 REDs stay RED.", ["SPIN-W0C2A"], ["FCP.W0C2LieBracket.originalSource48K_lieBracket", "originalSource48K_lieDefect_eq_zero"]),
 "PE-RWEX1": (51435670941, "Classical rotational bound and core anticommutators", "source_rotational_bound, sharp constant, potential_ge, and mixed_anticommutator on the physical smooth core. No spectral or closed-domain claim.", [], []),
 "PE-CELL1": (51461241168, "Closed charges anticommute; confining-moment compactness", "On Dom H, for unequal charges; 256 divides finite positive eigenspace dimensions; compactness from any confining weight. The linear-weight case was already A-03 and A-04.", ["PE-RWEX1", "A-03"], []),
 "PE-ZMR1": (51471375077, "Rotation generator as a charge anticommutator sum", "J_ij = sum {Q, Lambda} and spinor covariance on the full smooth core, every N. Core algebra only.", [], []),
 "PE-ZMI1": (51480186595, "Every zero mode is rotation invariant", "H u = 0 implies the paired Haar projection fixes u, original SU(2) model. No existence, uniqueness, isolation or gap; vacuous if the kernel is zero.", ["PE-ZMR1", "PE-G18HBD33"], []),
}
pins, records = {}, []


def pin(p):
    pins[p] = tree[p]
    return p


by_run = {x["run"]: x for x in ledger["rows"]}
seen = set()
reds = sorted(p for p in tree if p.startswith(PI + "FIXED52_") and re.search(r"_(RED|FAILURE|INTERRUPTION)_", p) and p.endswith(".md"))
used = set()
for rid, (run, title, scope, pre, hand) in G.items():
    x = by_run[run]
    b = bind[run]
    own = [p for p in b["own_sources"] if p in tree and tree[p] == b["own_sources"][p] and p not in seen]
    seen |= set(own)
    letter = rid.split("-")[-1]
    hist = []
    for p in reds:
        if rid.startswith("PE-FIXED52") and re.match(rf"FIXED52_{letter}_", Path(p).name):
            t = (ROOT / p).read_text()
            for i in dict.fromkeys(int(i) for i in re.findall(r"(?<!\d)(4[89]\d{9}|5\d{10})(?!\d)", t)):
                r = runs.get(i)
                if r and r["conclusion"] == "failure" and i not in used and f"-{letter.lower()}" in r["name"].lower().replace("fixed52-", "-"):
                    used.add(i)
                    hist.append({"run_id": i, "tested_commit": r["head_sha"], "evidence_record": pin(p)})
                    break
    new = first.get(run, [])
    rec = {"id": rid, "title": title, "status": "INTEGRATED_STRICT", "track": "quantum-information" if rid.startswith("QIT") else "physical-existence",
           "scope": scope, "prerequisites": pre, "evidence_record": pin(x["receipt"]), "source_paths": [pin(p) for p in own[:12]],
           "run_id": run, "tested_commit": x["tested_commit"], "aliases": [rid.removeprefix("PE-").removeprefix("QIT-")],
           "named_roots": hand or (new if len(new) <= 60 else [n for n in new if not re.search(r"\d{2}", n.split(".")[-1])][:60])}
    if hand:
        rec["axiom_evidence"] = "The per-root reports are in the preserved run artifact, not in the job log. Read on 2026-12-23: standard axioms only."
    if hist:
        rec["red_history"] = hist
    records.append(rec)

CA = "research/claim-a-20261223/"
ROUTE, CONTRACT = CA + "CLAIM_A_ROUTE_2026_12_23.md", CA + "CLA1_CONTRACT_2026_12_23.md"
REVIEW = "research/methodology/BFSS_EVIDENCE_LED_UNIFICATION_BRANCH_REVIEW_2026_11_23.md"
AUD = "research/zero-modes-20261223/ZERO_MODE_AUDIT_AND_ESTIMATE_2026_12_23.md"
CELL = "research/colour-cell-20261223/COLOUR_CELL_ASSESSMENT_2026_12_23.md"
O5 = PI + "FIXED52_O5_RESEARCH_CHECKPOINT_2026_12_22.md"


def rec(i, title, status, scope, pre, ev, aliases=(), roots=(), sources=(), **kw):
    records.append({"id": i, "title": title, "status": status, "track": kw.pop("track", "physical-existence"), "scope": scope, "prerequisites": list(pre),
                    "evidence_record": pin(ev), "source_paths": [pin(s) for s in sources], "aliases": list(aliases), "named_roots": list(roots), **kw})


KL = "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/"
rec("PE-P2C2", "Fermion field growth bound on the original carrier", "INTEGRATED_STRICT", "originalMasslessFermionField_inner_lower with the explicit, non-sharp constant fermionGrowthConstant. Supplies obligation O-02 in that form.",
    [], "research/spectral-p2-original-field/P2C2_GREEN_43174015946_ACCEPTANCE_AND_CORE_GATE.md", ["P2C2", "fermion growth", "linear growth"],
    ["FCP.BFSSP2C2OriginalMasslessGrowth.originalMasslessFermionField_growth", "FCP.BFSSP2C2OriginalMasslessGrowth.originalMasslessFermionField_inner_lower"],
    [KL + "BFSSP2C2OriginalMasslessGrowthBinding.lean"], run_id=43174015946, tested_commit=by_run[43174015946]["tested_commit"])
rec("LOC-ESCAPE", "Non-singlet part escapes every ball at low energy", "LOCAL_LEAN_REPLAY", "SU(2), invariant core, uniform over rotation types, no rate. Local replay only; not in any gate. Not a gap.",
    ["PE-ZMI1", "PE-GM5E10"], "research/zero-modes-20261223/GEMINI_ROTATION_REVIEW_ASSESSMENT_2026_12_23.md", ["NonsingletEscape"],
    ["FCP.NonsingletEscape.nonsinglet_escape"], ["research/zero-modes-20261223/lean/NonsingletEscape.lean"])
rec("AN-CONFINE-NOV23", "November 23 confinement manuscript for vacuum-excluded rotation types", "ANALYTICAL_DERIVATION",
    "Phase III 006, 007, 018 and manuscript 019 on branch research/evidence-led-unification-20261123, commit 986fcbb53d1cde5e72aa11d5fed6cbb039897f7d (019 is blob "
    + subprocess.check_output(["git", "rev-parse", "986fcbb53d1cde5e72aa11d5fed6cbb039897f7d:research/foundations/PHASE_III_ORDINARY_SECTOR_CONFINEMENT_MANUSCRIPT_019_2026_11_23.md"], cwd=ROOT, text=True).strip()
    + "). Same sectors as Claim A: vacuum-excluded is equivalent to lambda2 + lambda3 >= 3. Claims one constant for all such types. Internal, conditional on its interfaces I1 to I4, no external review. The pinned review predates 010 to 020.",
    [], REVIEW, ["vacuum-excluded", "confinement manuscript", "fixed-colour cones", "Phase III 019"], track="unification")
rec("PE-CLA1", "CLA1: frozen bound for whole rotation types at one slice", "INTEGRATED_STRICT",
    "Slices x_c = r e_o of the original paired SU(2) core: frozen energy at least sqrt2 r (lambda2 + lambda3 - 2) on finite-dimensional highest-weight spaces. Not Claim A, not the charge form.", ["PE-ZMR1"],
    CA + "CLA1_GREEN_2026_12_23.md", ["CLA1", "KN-CLA1", "51503355189"], ["FCP.SliceField.frozenEnergy_type_bound", "FCP.SliceBound.slice_frozen_bound", "FCP.TypeBound.type_bound"],
    [CA + "lean/SliceField.lean", CA + "lean/SliceTypeBound.lean", CONTRACT], run_id=51503355189, tested_commit="f0c341a2682f5d9784f10e8c6e14e7a6826fd451")
# One run, one qualified record: the checker rejects a second record with the same run. The former working names are aliases.
rec("PE-CLA2", "CLA2: Claim A inequality, compactness and positivity for lambda2 + lambda3 >= 3 on the smooth core", "INTEGRATED_STRICT",
    "c int |x||f|^2 <= q(f) + C int |f|^2 on finite-dimensional rotation-stable core spaces with one N >= 3, constants uniform; bounded energy and norm give a totally bounded set; q(f) >= eps |f|^2 with one eps > 0. Also the frozen bound in every direction (direction_bound), the valley and cone bounds, V >= e0 |x|^4 off the cones, the finite colour partition, and existence of highest-weight vectors. Same estimate as atlas obligation O-04, on the core. N = lambda2 + lambda3 is classical and not formalised. Not a gap of the full Hamiltonian; types with lambda2 + lambda3 <= 2 are untouched.",
    ["PE-CLA1", "PE-RWEX1", "PE-ZMI1", "PE-P2C2"], CA + "CLA2_GREEN_2026_12_24.md",
    ["CLA2", "Claim A", "KN-CLAIMA", "KN-SECTOR-POSITIVE", "KN-CLAIMA-WEIGHTS", "KN-CLAIMA-CELLS", "KN-CLAIMA-FAR", "KN-CLAIMA-DIRECTIONS", "KN-CLAIMA-FUBINI", "LOC-CONE", "LOC-DIRECTIONS", "51553660709"],
    ["FCP.ClaimA.claim_a", "FCP.ClassBound.class_bound", "FCP.HeavyPositivity.heavy_positive", "FCP.LowEnergy.heavy_totallyBounded", "FCP.LowEnergy.no_orthonormal_sequence", "FCP.TypeStates.exists_highest_core",
     "FCP.ColourPartition.exists_partition", "FCP.AngularCutoff.cut_class", "FCP.ColourNet.V_ge_net", "FCP.CellBound.cell_bound", "FCP.ValleyBound.valley_bound", "FCP.FrameField.direction_bound"],
    [CA + f"lean/{f}.lean" for f in ("ClaimA", "ClassBound", "HeavyPositivity", "LowEnergy", "TypeStates", "ColourPartition", "AngularCutoff", "ColourNet", "CellBound", "ValleyBound", "FrameField")],
    run_id=51553660709, tested_commit="a7972d56112b879e3c466bb52747e71ccaca4b15")
rec("PE-CLA3", "CLA3: discrete spectrum of the charge form closed from the heavy core functions", "INTEGRATED_STRICT", "All types with lambda2 + lambda3 >= 3 together: the heavy core functions form a nonzero linear space; the form closed from it has a smallest eigenvalue l0 > 0, finite multiplicities, finitely many eigenvalues below any bound, complete eigenvectors. Not a gap or ground state of the Hamiltonian.",
    ["PE-CLA2"], CA + "CLA3_GREEN_2026_12_24.md", ["heavy sector", "CLA3", "LOC-HEAVY", "heavy_sector", "mixed types", "51618546968"], ["FCP.HeavySector.heavy_sector", "FCP.HeavySpace.heavy_bound", "FCP.FormSpectrum.eig_complete", "FCP.HeavyNonzero.heavy_ne_bot"],
    [CA + f"lean/{f}.lean" for f in ("HeavySector", "HeavySpace", "FormSpectrum", "HeavyNonzero", "MixedTypes", "HeavySpectrum", "HeavyRaise")],
    run_id=51618546968, tested_commit="752bad86d8b40cdb9293306dd07048fc77fa294c")
rec("PE-CLA4", "CLA4: positive eigenvalues of the original SU(2) Hamiltonian", "INTEGRATED_STRICT", "An orthonormal sequence of eigenvectors in the domain of the original closed Hamiltonian, with positive eigenvalues tending to infinity; in the closure of the gauge-invariant heavy core functions the eigenvectors are complete, with a smallest eigenvalue and finite multiplicities. Main theorem of the October 5 manuscript of family 270 (preprints/Positive-eigenvalues-of-the-relative-SU-2-BFSS-Hamiltonian-October-5-2026), by another proof. Nothing about lambda2 + lambda3 <= 2; not a gap or ground state.",
    ["PE-CLA3", "PE-ZMI1"], CA + "CLA4_GREEN_2026_12_24.md", ["CLA4", "LOC-POSEIG", "51636320709", "positive eigenvalues", "family 270", "KN-CLAIMA-CLOSED", "bound states", "arXiv:2611.14512"],
    ["FCP.PositiveEigenvalues.main_theorem", "FCP.PhysicalSpectrum.physical_spectrum", "FCP.OriginalEigenvectors.eig_iff_hamiltonian", "FCP.HeavySplit.heavy_split", "FCP.Approximation.exists_approximation"],
    [CA + f"lean/{f}.lean" for f in ("PositiveEigenvalues", "PhysicalSpectrum", "OriginalEigenvectors", "HeavySplit", "Approximation", "FiniteCore", "KernelSmoothing", "PhysicalNonzero")],
    run_id=51636320709, tested_commit="357bfa74e2a407cade6954d57f0b3a6a6e3e0b43")
LIGHT = CA + "LIGHT_TYPES_2026_12_24.md"
rec("PE-CLA5", "CLA5: rotation-invariant bound states of the original SU(2) Hamiltonian", "INTEGRATED_STRICT", "An orthonormal sequence of rotation-invariant eigenvectors in the domain of the original closed Hamiltonian, with positive eigenvalues tending to infinity. No hypotheses. Uses the invariance of the FIXED52 seed, inherited from the BU closure, not O5. Also the transfer of eigenvectors by charges (Partners; implications). Argued before in arXiv:2611.14512. Nothing about zero energy; not a gap or ground state. Attempt 1 was a runner shutdown.",
    ["PE-CLA4", "PE-CELL1", "PE-G18HBD33", "PE-FIXED52-BU"], CA + "CLA5_GREEN_2026_12_24.md", ["CLA5", "51672156549", "LOC-SINGLETS", "LOC-PARTNERS", "KN-SINGLET-WITNESS", "singlet bound states", "rotation-invariant bound states", "five charges", "partners", "superpartner", "light types", "multiplet"],
    ["FCP.NativeSinglets.main_theorem", "FCP.SingletBoundStates.main_theorem", "FCP.SingletShells.exists_shell", "FCP.SingletWitness.five_physical", "FCP.FiveCharges.five_eqs", "FCP.SeedWitness.seed_five", "FCP.Partners.charge_step", "FCP.Partners.partner", "FCP.Partners.partner_light", "FCP.Partners.partner_singlet"],
    [CA + f"lean/{f}.lean" for f in ("NativeSinglets", "SingletBoundStates", "SingletShells", "SingletWitness", "FiveCharges", "ChargeSymbol", "SeedWitness", "Partners")] + [CA + "ROTATION_INVARIANT_2026_12_24.md"],
    run_id=51672156549, tested_commit="b6e03af87f573cc76d23f66ca8f8f5db3f8a5a04")
rec("PE-CLA7", "CLA7: the discrete part of the original SU(2) Hamiltonian", "INTEGRATED_STRICT", "The smallest closed charge-stable subspace K of the physical space containing the gauge-invariant heavy core functions reduces every charge and H. On K the spectrum is discrete, positive, with finite multiplicities and complete eigenvectors; on the complement it is still [0, infinity); zero-energy vectors are orthogonal to K. That K is the sum of the multiplets with R not (l,0,0,0) is analytical. No ground state.",
    ["PE-CLA4", "PE-CLA6", "PE-CELL1"], CA + "CLA7_GREEN_2026_12_24.md", ["CLA7", "51737189051", "LOC-DISCRETE-PART", "discrete part", "charge closure", "reducing subspace", "multiplets", "superpartner", "scattering sector"],
    ["FCP.DiscretePart.main_theorem", "FCP.DiscretePart.zero_mode", "FCP.ChargeClosure.discretePart", "FCP.ChargeClosure.gen_finite", "FCP.ChargeClosure.complement", "FCP.ChargeClosure.reduces_charge", "FCP.Reduction.reduce"],
    [CA + f"lean/{f}.lean" for f in ("DiscretePart", "ChargeClosure", "Reduction")] + [CA + "DISCRETE_PART_2026_12_24.md"],
    run_id=51737189051, tested_commit="6a6257209f2a40ae5200f954e18e71a44d9a60d4")
rec("PE-RIS1", "RIS1: the spectrum of the original SU(2) Hamiltonian on rotation-invariant states is [0, infinity)", "INTEGRATED_STRICT", "Gauge-invariant, rotation-invariant states, relative SU(2) model, no hypotheses. For real E, H0 - E restricted to vectors fixed by the rotation average is bounded below and onto iff E < 0; the restricted operator is self-adjoint with spectrum [0, infinity) as a set of complex numbers; approximate eigenvectors for every E >= 0. Trial functions exp(ikr) chi(r/L) exp(-V/(sqrt2 r)) p(Y/r) s. Says nothing about a zero-energy eigenvector or uniqueness of the channel.",
    ["PE-CLA6", "PE-CLA5"], "research/invariant-spectrum-20261225/RIS1_GREEN_2026_12_26.md", ["RIS1", "51972620608", "AN-INVARIANT-SPECTRUM", "rotation-invariant spectrum", "singlet spectrum", "scattering channel", "trial function", "valley", "Yukawa", "lowest level", "good shells", "pointwise Hamiltonian"],
    ["FCP.InvariantSpectrum.main", "FCP.InvariantSpectrum.main_theorem", "FCP.CoreHamiltonian.square_apply", "FCP.PointwiseHamiltonian.averaged_square", "FCP.FieldPowers.field_eq", "FCP.Channel.channel", "FCP.Transport.same_anchor", "FCP.AnchorLevels.rank_one_point", "FCP.PhaseCalc.scalar_identity", "FCP.PointEstimate.estimate", "FCP.Trial.trial_ratio", "FCP.Invariance.average_core_of_planes", "FCP.ShellMass.good_index", "FCP.Levels.levels", "FCP.RankOne.rank_one", "FCP.SeedSum.tree_value", "FCP.WholeSpectrum.spectrum_eq", "FCP.FullRotations.Hinv_selfAdjoint", "FCP.FullRotations.all_planes", "FCP.FullRotations.space_onto", "FCP.ThirtySixPlanes.invariant_iff_planes", "FCP.ReducedSpectrum.spectrum_part", "FCP.ReducedSpectrum.part_selfAdjoint", "FCP.ReducedSpectrum.nonreal", "FCP.QuarterTurn.quarter", "FCP.QuarterTurn.commutator_quad", "FCP.Onto.generate", "FCP.FermionAlgebra.K_bracket"],
    ["research/invariant-spectrum-20261225/RESULT_2026_12_25.md", "research/invariant-spectrum-20261225/gate/ContractStatements.lean", "research/invariant-spectrum-20261225/PROOF.md", "research/invariant-spectrum-20261225/PROOF_OBLIGATION.md", "research/invariant-spectrum-20261225/REUSE_AUDIT_2026_12_25.md"] + [f"research/invariant-spectrum-20261225/lean/{f}.lean" for f in "ShellMass Levels FilterBound RankOne SeedSum PointwiseHamiltonian CoreHamiltonian FieldPowers TreeFunctional Channel Transport PairLevels AnchorLevels FieldBound LineCalc PotentialCalc PhaseCalc FilterCalc PointEstimate Exponent Cutoff Trial Invariance InvariantSpectrum".split()] + [f"research/invariant-spectrum-20261225/supplement/{f}.lean" for f in "QuarterTurn ReducedSpectrum Onto FermionAlgebra FullRotations WholeSpectrum ThirtySixPlanes ControlColour ControlPhase".split()] + ["research/invariant-spectrum-20261225/DEPENDENCY_PROVENANCE_2026_12_26.md", "research/invariant-spectrum-20261225/RIS1_CONTRACT_2026_12_26.md", "research/invariant-spectrum-20261225/qualify_ris1.py", "research/invariant-spectrum-20261225/INDEPENDENT_REVIEW_SUPPLEMENT_2026_12_26.md"],
    run_id=51972620608, tested_commit="2f141b8318e673514c80d6c798afbf08441ec2b4")
rec("PE-EPW1", "The spectrum of H on each space W_m (states that rotate like one function of degree 2m) is [0, infinity)", "INTEGRATED_STRICT", "EPW1 GREEN, run 52016781890; 9 modules replayed there, 106 inherited from RIS1 by hash. W_m is not a full rotation sector for m >= 1 (WeightSlice.stable_iff). Gauge-invariant states that rotate like (sum_A (x_0A + i x_1A)^2)^m reduce H, the restriction is self-adjoint with spectrum [0, infinity), for every m; orthogonal for different m; m = 0 is RIS1. Nothing about odd l, the multiplet label R, uniqueness of channels or zero energy.",
    ["PE-RIS1", "PE-CLA6"], "research/partial-waves-20261226/EPW1_GREEN_2026_12_26.md", ["EPW1", "52016781890", "LOC-EVEN-WAVES", "partial waves", "even partial wave", "rotation type (2m,0,0,0)", "reducing subspace", "highest weight", "isotropic polynomial"],
    ["FCP.EvenWaves.spectrum_eq", "FCP.EvenWaves.near", "FCP.EvenWaves.orthogonal", "FCP.EvenWaves.zero_wave", "FCP.EvenWaves.Hwave_selfAdjoint", "FCP.WeightSlice.stable_iff", "FCP.WeightSlice.exists_orthogonal", "FCP.PartialWaves.not_regular_wave", "FCP.PartialWaves.product_mem", "FCP.Reducing.commutes_joint", "FCP.Reducing.not_regular", "FCP.FarTrial.far", "FCP.Estimate.lower", "FCP.Estimate.charge_norm", "FCP.Wave.exists_pair", "FCP.Rotated.act_mul"],
    ["research/partial-waves-20261226/" + f for f in ("PROOF_OBLIGATION.md", "REVIEW_GROK_2026_12_26.md", "REVIEW_DISPOSITION_2026_12_26.md", "CONTRACT_PROPOSAL_2026_12_26.md", "qualify_epw1.py", "EPW1_CONTRACT_2026_12_26.md", "EPW1_RUN_2026_12_26.md", "RESULT_2026_12_26.md", "REVIEW_DEFINITIONS_GROK_2026_12_26.md", "REVIEW_DISPOSITION_DEFINITIONS_2026_12_26.md", "supplement/Convention.lean", "supplement/WeightSlice.lean", "gate/WaveStatements.lean")] + [f"research/partial-waves-20261226/lean/{f}.lean" for f in "Reducing FarTrial Wave Rotated Estimate PartialWaves EvenWaves".split()],
    run_id=52016781890, tested_commit="62de9125622890fd423fecf6a8faa1f657c38e89")
rec("LOC-ROTATION-SECTOR", "The spectrum of H on rotation-stable spaces V_m containing W_m is [0, infinity) (local Lean)", "LOCAL_LEAN_REPLAY", "Compiled and replayed in SEC1 as part of the proof; the qualified form is PE-SEC1. V_m: gauge-invariant states satisfying every relation that holds for all rotated copies of h_m. Stable under all rotations, reduces H, spectrum [0, infinity). Completeness of V_m: record LOC-EVEN-COMPLETE. Next to it: a plan (analytical) for discrete spectrum at odd l, and the finding that the CLA2 colour cells are not invariant under the half-turn reversing their direction.",
    ["PE-EPW1"], "research/rotation-sectors-20261226/RESULT_EVEN_2026_12_26.md", ["full sector", "rotation sector", "isotypic", "odd partial wave", "Weyl half-turn", "odd l"],
    ["FCP.RotationSector.spectrum_eq", "FCP.RotationSector.stable", "FCP.RotationSector.W_le", "FCP.RotationSector.strictly_larger"],
    ["research/rotation-sectors-20261226/PROOF_OBLIGATION_ODD.md", "research/rotation-sectors-20261226/checks/odd_sign.py", "research/rotation-sectors-20261226/lean/RotationSector.lean"])
rec("LOC-LOWEST-LEVEL", "The lowest frozen fermion level has no component of odd type (local Lean)", "LOCAL_LEAN_REPLAY", "Compiled and replayed in ODS1 as part of the proof; not itself a statement of that contract. Fermions only, frozen direction axis 8, original gamma matrices: a vector of the lowest heavy level that is killed by five rotation generators of the axes 0..6 is unchanged by the rotation by pi in the plane (8,7) followed by the colour half-turn. Proof by the extended Hamming code. No statement about functions, the Hamiltonian or its spectrum.",
    ["LOC-ROTATION-SECTOR"], "research/rotation-sectors-20261226/LOWEST_LEVEL_2026_12_26.md", ["Hamming code", "light fermions", "lowest level", "SO(7) invariants", "colour half-turn", "anticommuting words", "Clifford normal form"],
    ["FCP.LowestLevel.half_turn", "FCP.LowestLevel.odd_vanishes", "FCP.LowestLevel.heavy_generator", "FCP.LightInvariants.light", "FCP.LightInvariants.code", "FCP.CliffordWords.four", "FCP.CliffordWords.word_eq", "FCP.CliffordWords.joint"],
    [f"research/rotation-sectors-20261226/lean/{f}.lean" for f in "CliffordWords LightInvariants LowestLevel".split()])
rec("LOC-FROZEN-GAP", "Gap above the lowest level of oscillators and commuting occupation numbers, abstract form (local Lean)", "LOCAL_LEAN_REPLAY", "Compiled and replayed in ODS1 as part of the proof; not itself a statement of that contract. Hilbert-space-valued Poincare inequality for the weight exp(-w|x|^2) with a constant that is not sharp, combined with commuting symmetric idempotents. The 16 heavy modes of the frozen coupling are instances. Not yet applied to the original frozen energy. No statement about the spectrum.",
    ["LOC-LOWEST-LEVEL"], "research/rotation-sectors-20261226/ENERGY_GAP_2026_12_26.md", ["Gaussian Poincare inequality", "oscillator gap", "occupation numbers", "Maurey Pisier rotation", "frozen gap", "spectral gap of the harmonic oscillator"],
    ["FCP.GaussianGap.gap", "FCP.GaussianGap.pair_bound", "FCP.GaussianGap.turn_preserving", "FCP.FrozenGap.frozen_gap", "FCP.FrozenGap.no_lowest", "FCP.FrozenGap.empty_comm", "FCP.HeavyModes.lowest", "FCP.HeavyModes.idem"],
    [f"research/rotation-sectors-20261226/lean/{f}.lean" for f in "GaussianGap FrozenGap HeavyModes".split()])
rec("LOC-SLICE-GAP", "Gap of the original frozen energy above its lowest level, on slices along axis 8 (local Lean)", "LOCAL_LEAN_REPLAY", "Compiled and replayed in ODS1 as part of the proof; not itself a statement of that contract. Conditional: the component of f in the lowest level is assumed to vanish for every value of the two coordinates along the frozen direction. That is not yet proved for any state. Constant not sharp. Also: the lowest level commutes with rotations fixing axis 8 and with the combined half-turn, and does not depend on the colour axis of the half-turn. No statement about the spectrum.",
    ["LOC-FROZEN-GAP", "LOC-LOWEST-LEVEL"], "research/rotation-sectors-20261226/SLICE_GAP_2026_12_26.md", ["frozen energy gap", "half-turn axis", "slice coordinate", "zero-point energy", "occupation numbers", "turned colour axes"],
    ["FCP.SliceGap.slice_gap", "FCP.SliceGap.generic_gap", "FCP.SliceGap.field_eq", "FCP.FibreGap.fibre_gap", "FCP.LevelSymmetry.level_comm", "FCP.LevelSymmetry.odd_component", "FCP.TurnedLevel.number_turn", "FCP.TurnedLevel.odd_component_turned"],
    [f"research/rotation-sectors-20261226/lean/{f}.lean" for f in "LevelSymmetry FibreGap SliceGap TurnedLevel".split()])
rec("LOC-ODD-BOUND", "Odd type (l,0,0,0): energy bound for actual core functions in every direction, one colour axis (local Lean)", "LOCAL_LEAN_REPLAY", "Compiled and replayed in ODS1 as part of the proof; not itself a statement of that contract. For the module generated by highest-weight functions of type (l,0,0,0), l odd, with symmetry under the colour half-turns reversing colour c: sqrt2/(64 pi^2) times the integral of |u||f|^2 is at most kinetic plus potential plus field of the frozen part u. Contains: the gauge half-turn on fermions equals the product of 32 Majoranas; covariance of potential, field and energy density on every fermion vector. No cells, no statement about the spectrum. A witness for the hypotheses by exact count, not formalised.",
    ["LOC-SLICE-GAP", "PE-RIS1"], "research/rotation-sectors-20261226/ODD_BOUND_2026_12_26.md", ["colour half-turn", "vacuum phase", "gauge half-turn Majorana product", "field covariance", "energy density covariance", "Gaussian average", "odd partial wave", "64 pi^2"],
    ["FCP.OddBound.odd_bound", "FCP.OddBound.d₀_value", "FCP.OddComponent.odd_module", "FCP.GaugeHalfTurn.gauge_half", "FCP.HalfTurnPhase.phase", "FCP.HalfTurnFlow.half_flow", "FCP.PlaneCovariance.field_covariance", "FCP.PlaneCovariance.density_covariance", "FCP.AllDirections.all_directions", "FCP.ModuleAction.keeps"],
    [f"research/rotation-sectors-20261226/lean/{f}.lean" for f in "HalfTurnPhase GaugeHalfTurn HalfTurnFlow SliceTurn OddAverage CoreGenerator OddComponent ModuleAction PlaneCovariance AllDirections OddBound".split()])
rec("PE-ODS1", "ODS1: for every odd l > 0 the original SU(2) Hamiltonian has purely discrete, positive spectrum on S_l, the closed span of the gauge-invariant core functions of type (l,0,0,0)", "INTEGRATED_STRICT", "ODS1 GREEN, run 52081288842; 34 modules replayed there, 114 inherited by hash from RIS1, EPW1 and CLA7. For each odd l > 0 the closed span S of gauge-invariant core functions of type (l,0,0,0) reduces the original Hamiltonian; the spectrum of the restriction is the set of its eigenvalues: infinitely many, finitely many below any bound, all at least some positive number, finite multiplicities. S is rotation stable and contains every weak highest-weight state of the type. Not a gap of the Hamiltonian. Nothing about even l or zero energy.",
    ["LOC-ODD-BOUND", "PE-CLA4", "PE-CLA3", "PE-CLA2", "PE-CLA7", "PE-EPW1"], "research/rotation-sectors-20261226/ODS1_GREEN_2026_12_27.md", ["ODS1", "52081288842", "LOC-ODD-SPECTRUM", "odd partial wave", "discrete spectrum", "extra cut-off", "finite partition", "IMS localisation", "gauge moves the cut-off", "linear lower bound"],
    ["FCP.OddStatements.T6", "FCP.OddStatements.T7", "FCP.OddStatements.T2", "FCP.OddTarget.target", "FCP.OddTarget.weak_mem", "FCP.OddTarget.Hodd_spectrum", "FCP.OddLevel.phys_ne_bot", "FCP.EigenSplit.spectrum_eq", "FCP.OddNonzero.odd_levels", "FCP.OddNonzero.odd_ne_bot", "FCP.OddNonzero.odd_infinite", "FCP.OddTurn.v_isVec", "FCP.VectorFamily.generated_meets", "FCP.VectorFamily.isVec_of_planes", "FCP.OddSpectrum.odd_spectrum", "FCP.OddSpectrum.odd_positive", "FCP.OddSpectrum.odd_split", "FCP.OddSpace.space_bound", "FCP.OddSpace.totallyBounded", "FCP.OddClass.odd_class_bound", "FCP.OddClass.odd_direction", "FCP.ExtraCut.exists_cut", "FCP.GaugeCut.form_cut"],
    [f"research/rotation-sectors-20261226/lean/{f}.lean" for f in "GaugeCut ExtraCut OddClass OddSpace OddSpectrum VectorFamily OddFamily OddTurn OddNonzero EigenSplit OddLevel OddTarget".split()] + ["research/rotation-sectors-20261226/" + f for f in ("RESULT_ODD_2026_12_26.md", "gate/OddStatements.lean", "qualify_ods1.py", "ODS1_CONTRACT_2026_12_26.md", "ODS1_AMENDMENT_PROPOSAL_2026_12_27.md", "reviews/ASSESSMENT_GEMINI_ODD_2026_12_26.md", "reviews/ASSESSMENT_GEMINI_STATEMENTS_2026_12_27.md", "supplement/OddBridge.lean", "supplement/TurnDerivative.lean")],
    run_id=52081288842, tested_commit="d80c173ef9072392bb57aa3b4293ee07b06b7571")
rec("LOC-EVEN-COMPLETE", "V_m is exactly the space of type (2m,0,0,0), and different V_m are orthogonal (local Lean)", "LOCAL_LEAN_REPLAY", "Compiled and replayed in SEC1 as part of the proof; the qualified form is PE-SEC1. For every m: V_m contains every weak highest-weight state of type (2m,0,0,0) and is the closed span of the modules generated by gauge-invariant core functions with those equations; V_m and V_n are orthogonal for m != n. For odd l the core functions of ODS1 are the same kind of span. With ODS1: on type (l,0,0,0) the spectrum is [0, infinity) for even l, discrete and positive for odd l > 0. Identification with the full isotypic subspace: PE-SEC1. Route for the first part proposed by the Mathematics Assistant.",
    ["LOC-ROTATION-SECTOR", "PE-ODS1"], "research/rotation-sectors-20261226/RESULT_EVEN_COMPLETE_2026_12_27.md", ["even partial wave", "completeness", "parity of l", "highest weight uniqueness", "orbit span", "negative control transverse equations"],
    ["FCP.EvenTarget.weak_mem", "FCP.EvenSpan.V_eq", "FCP.EvenSpan.V_orthogonal", "FCP.SameLevel.phys_eq", "FCP.PairAction.relation", "FCP.TopWeight.top_unique"],
    ["research/rotation-sectors-20261226/PROOF_OBLIGATION_EVEN.md", "research/rotation-sectors-20261226/reviews/ASSESSMENT_ASSISTANT_EVEN_2026_12_27.md", "research/rotation-sectors-20261226/reviews/even_control_checks.py"] + ["research/rotation-sectors-20261226/lean/" + m + ".lean" for m in "TopWeight GenRot PairAction EvenReference EvenTarget TopSpan OrbitAlgebra TurnRot OrbitSpan OrbitLevel EvenSpan SameLevel".split()])
rec("PE-SEC1", "SEC1: on the whole rotation sector of type (l,0,0,0) the spectrum of the original SU(2) Hamiltonian is the set [0, infinity) for even l, purely discrete and positive for odd l; the sectors are mutually orthogonal", "INTEGRATED_STRICT", "SEC1 GREEN, run 52167894368; 17 modules replayed there, 151 inherited by hash from RIS1, EPW1, CLA7 and ODS1. For every natural l: a nonzero gauge-invariant core highest-weight function exists; its rotated copies span a finite-dimensional irreducible representation; K_l is the closed span of all rotation-stable subspaces of the physical space isomorphic to it; K_l is orthogonal to K_l' for l != l'. K_{2m} is V_m, K_l for odd l is the space of ODS1. No Peter-Weyl theorem used. Analytical consequence: essential spectrum on K_l is [0, infinity) for even l and empty for odd l. Not continuous spectrum; no other types.",
    ["LOC-EVEN-COMPLETE", "PE-ODS1", "PE-CLA6"], "research/rotation-sectors-20261226/SEC1_GREEN_2026_12_27.md", ["SEC1", "52167894368", "LOC-SECTOR", "isotypic component", "whole sector", "irreducible representation", "essential spectrum", "Peter-Weyl", "unified orthogonality"],
    ["FCP.Sector.isotypic", "FCP.Sector.rep_irreducible", "FCP.Sector.K_orthogonal", "FCP.Sector.weak_mem", "FCP.Sector.K_even", "FCP.Sector.K_odd", "FCP.SectorStatements.S3", "FCP.SectorStatements.S6c", "FCP.SectorStatements.S7c", "FCP.SectorStatements.S7d", "FCP.SectorStatements.S5"],
    ["research/rotation-sectors-20261226/RESULT_SECTOR_2026_12_27.md", "research/rotation-sectors-20261226/SEC1_CONTRACT_2026_12_27.md", "research/rotation-sectors-20261226/qualify_sec1.py", "research/rotation-sectors-20261226/reviews/ASSESSMENT_ASSISTANT_SECTOR_STATEMENTS_2026_12_27.md", "research/rotation-sectors-20261226/PROOF_OBLIGATION_SECTOR.md", "research/rotation-sectors-20261226/reviews/ASSESSMENT_ASSISTANT_RESPONSE_2026_12_27.md", "research/rotation-sectors-20261226/reviews/ASSESSMENT_GROK_SECTOR_2026_12_27.md", "research/rotation-sectors-20261226/CONTRACT_PROPOSAL_SECTOR_2026_12_27.md"] + ["research/rotation-sectors-20261226/lean/" + m + ".lean" for m in "SectorAlgebra Sector SectorStatements".split()],
    run_id=52167894368, tested_commit="6e3d86f95d620e869c58d1ec48b11ed7c3f5a68e")
rec("PE-DPO1", "DPO1: the heavy and the odd rotation types generate, under the charges, a reducing subspace with purely discrete positive spectrum; on its complement the spectrum is the set [0, infinity); one lower bound and growth for all odd sectors", "INTEGRATED_STRICT", "DPO1 GREEN, run 52367252743; 5 modules replayed there, 168 inherited by hash from RIS1, EPW1, CLA7, ODS1 and SEC1. The smallest closed charge-stable space with the heavy core functions and the core functions of odd type reduces the charges and H; the part of H in it is self-adjoint with spectrum the set of its eigenvalues: infinite, locally finite, bounded below by some epsilon > 0, finite multiplicities, complete eigenvectors. The part in the complement has spectrum [0, infinity) as a set. It contains the space of CLA7 and every sector (n,0,0,0), n odd; zero-energy states are orthogonal to it. One positive lower bound for all odd sectors; finitely many of them below any energy; a max(n-s,0)^2 <= (E+C)^3. No values for the constants, not a gap of H, no multiplet labels (record AN-MULTIPLET-LABELS). Two of the statements follow notes of the Mathematics Assistant.",
    ["PE-CLA7", "PE-SEC1", "PE-ODS1"], "research/multiplets-20261227/DPO1_GREEN_2026_12_28.md", ["DPO1", "52367252743", "LOC-ODD-PART", "discrete part", "uniform gap odd sectors", "angular growth", "centrifugal", "spectrum of a reducing part"],
    ["FCP.ExtendedPart.main_theorem", "FCP.ExtendedPart.contains_sector", "FCP.ExtendedPart.contains_heavy", "FCP.ExtendedPart.zero_mode", "FCP.ExtendedPart.odd_uniform", "FCP.AngularGrowth.growth", "FCP.AngularGrowth.level_bound", "FCP.SpinSplit.weight_bound", "FCP.PartSpectrum.inside", "FCP.PartSpectrum.outside"] + ["FCP.PartStatements.D%d" % k for k in range(1, 10)],
    ["research/multiplets-20261227/" + f for f in ("RESULT_2026_12_27.md", "PROOF_OBLIGATION.md", "lean/ExtendedPart.lean", "lean/SpinSplit.lean", "lean/AngularGrowth.lean", "lean/PartSpectrum.lean", "lean/PartStatements.lean", "CONTRACT_PROPOSAL_DPO1_2026_12_28.md", "reviews/ASSESSMENT_GROK_MULTIPLETS_2026_12_28.md", "reviews/ASSESSMENT_GROK_DPO1_2026_12_28.md", "DPO1_CONTRACT_2026_12_28.md", "qualify_dpo1.py")],
    run_id=52367252743, tested_commit="427767b269d67f477b724666c0060c1cc83701de")
rec("AN-MULTIPLET-LABELS", "The space of DPO1 is the sum of all positive-energy multiplets except R = (l,0,0,0), l even; what is known for the even labels", "ANALYTICAL_DERIVATION", "Not in Lean, not part of DPO1. Read by Grok up to section 6. On R = (2,0,0,0) the spectrum is [0, infinity); for even n >= 2 the labels n-2, n, n+2 together have spectrum [0, infinity), so infinitely many even labels occur; among even labels the type (l,1,0,0) occurs only for the label l (proof of the Mathematics Assistant, every even l >= 2), so label l has spectrum [0, infinity) if and only if this type has, A second note, analytical, read once from outside and corrected, proves spectrum [0, infinity) for every even label, 0 included, by projecting the trial functions of EPW1 on one label; its key step was tested numerically. Next to it: the fixed-degree Weyl law N(E) ~ r_n c E^(9/4) of the Mathematics Assistant, an analytical draft, r_1 = 88506 computed.",
    ["PE-DPO1", "PE-SEC1", "PE-RIS1", "PE-CELL1"], "research/multiplets-20261227/MULTIPLET_LABELS_2026_12_28.md", ["multiplets", "odd multiplets", "even multiplets", "multiplet label", "superspin", "Clifford factorization", "isolating rotation type", "Weyl law", "eigenvalue counting", "angular multiplicity"],
    [], ["research/multiplets-20261227/" + f for f in ("EVEN_LABELS_PROOF_2026_12_28.md", "FORMALIZATION_PLAN_EVEN_LABELS_2026_12_28.md", "reviews/ASSESSMENT_EVEN_LABELS_2026_12_28.md", "checks/even_labels_independent_checks.py", "experiments/README.md", "experiments/first_order_charges.py", "PROOF_OBLIGATION_EVEN_LABELS_2026_12_28.md", "reviews/ASSESSMENT_GROK_DPO1_2026_12_28.md", "reviews/ASSESSMENT_ASSISTANT_ISOLATION_2026_12_28.md", "reviews/ASSESSMENT_ASSISTANT_ODD_COUNTING_2026_12_27.md", "checks/isolation_all_degrees.py", "checks/isolating_types.py", "checks/expected_shares.py", "checks/representation_checks.py")])
rec("AN-LIGHT", "Discrete spectrum on multiplets with R not (l,0,0,0); rotation-invariant bound states", "ANALYTICAL_DERIVATION", "One author, no independent review. Infinitely many rotation-invariant eigenvectors with positive energy, without assuming a ground state. The tensor form S x S x S x functions reproduces the count 2066 (exact computation). Published arguments: arXiv:2611.14512, arXiv:2611.17325; earlier conditional transfer: Phase III 006.",
    ["PE-CLA5", "PE-CLA4"], LIGHT, ["2066", "S x R"], [], [CA + "checks/light_types.py"])
rec("KN-LOW-TYPES", "Multiplets with R = (l,0,0,0), and zero energy", "OPEN_PROOF_OBLIGATION", "What the partner argument leaves open: multiplets S x (l,0,0,0), where published work expects scattering for even l only (arXiv:2611.14512), and zero-energy states, which have no partners.", ["PE-CLA4"], LIGHT)
rec("PE-CLA6", "CLA6: the spectrum of the original SU(2) Hamiltonian is [0, infinity)", "INTEGRATED_STRICT", "For real E, H - E has a bounded inverse on the whole physical space iff E < 0; for E >= 0 there are unit vectors in the domain with |(H - E) psi| as small as wanted. No hypotheses. No gap above zero. Theorem of de Wit, Luscher and Nicolai (1989); new is the machine-checked proof. Nothing about a zero-energy eigenvector.",
    ["PE-CLA5", "PE-CELL1"], CA + "CLA6_GREEN_2026_12_24.md", ["CLA6", "51712582034", "LOC-SPECTRUM", "KN-SPECTRUM", "essential spectrum", "continuous spectrum", "no gap", "spectral gap", "Weyl sequence", "scattering", "valley", "membrane instability"],
    ["FCP.SpectrumIff.main_theorem", "FCP.SpectrumIff.regular_iff", "FCP.FullSpectrum.main_theorem", "FCP.FullSpectrum.original_near", "FCP.SpectrumCriterion.hamiltonian_criterion", "FCP.ApproxSpectrum.square_approx", "FCP.ValleyNear.near_all", "FCP.ValleyVector.vec_cov", "FCP.ValleyVector.vec_norms", "FCP.ValleyAlgebra.cond_exp", "FCP.ValleyTrial.trial_charge", "FCP.ValleyTrial.integral_compare"],
    [CA + f"lean/{f}.lean" for f in ("SpectrumIff", "FullSpectrum", "ValleyNear", "ValleyProfile", "ValleyScaling", "ValleyEstimate", "ValleyDeriv", "ValleyTrial", "ValleyCharge", "ValleyVector", "ValleyAlgebra", "SpectrumCriterion", "ApproxSpectrum")] + [CA + "SPECTRUM_2026_12_24.md"],
    run_id=51712582034, tested_commit="1418ecccff1f1928f458a8d79525678b4a6f28e6")
rec("KN-O5-NATIVE", "Native proof of the seven O5 family identities", "OPEN_PROOF_OBLIGATION", "The only hypotheses left in FIXED52-BW. Exact at A+C level with N = 1. Native Lean route deferred by the owner for kernel cost.", ["PE-FIXED52-BW"], O5, ["O5", "family identities"])

REL = [("PE-FIXED52-BB", "KN-COLOR-BIND"), ("PE-FIXED52-BD", "KN-COLOR-FIX"), ("PE-FIXED52-BI", "KN-COLOR-CORES"), ("PE-FIXED52-BJ", "KN-COLOR-PROFILE"),
       ("PE-FIXED52-BK", "KN-PHYSICAL52"), ("PE-FIXED52-BS", "KN-WEIGHTED52"), ("PE-FIXED52-BW", "KN-ENERGY52"), ("PE-FIXED52-BU", "KN-APPLY68E"), ("QIT-W0C2B3", "QIT-W0C2B2-E1"),
       ("PE-P2C2", "O-02"), ("PE-CLA2", "O-04")]
NOTE = {"PE-FIXED52-BW": "Reduces the literal energy obligation to the seven O5 identities. The numerical step is not native.", "PE-P2C2": "Discharges the growth inequality with a non-sharp constant.",
        "PE-CLA2": "The same estimate with the sharp sector threshold, on finite-dimensional rotation-stable core spaces. Qualified in CLA2.", "QIT-W0C2B3": "The parent W0C2B2 bracket obligation is closed by this gate."}
relations = [{"from": a, "to": b, "kind": "scope_update", "scope": NOTE.get(a, "Discharges this obligation in the receipt's exact scope."), "evidence": next(r["evidence_record"] for r in records if r["id"] == a)} for a, b in REL]
relations += [{"from": a, "to": b, "kind": k, "scope": s, "evidence": e} for a, b, k, s, e in [
    ("A-03", "PE-CELL1", "donor_for", "core_linear_moment_totallyBounded (run 42318037096, November 6) already proved the linear-moment case that CELL1 proves again.", by_run[51461241168]["receipt"]),
    ("A-04", "PE-CELL1", "donor_for", "weightedClosure_sqrt_radial_totallyBounded (run 42320696105) is the closed linear-moment case.", by_run[51461241168]["receipt"]),
    ("IBI-SO3-HOM", "PE-CLA2", "applicable_to", "Every colour rotation is the adjoint action of an original SU(2) element. Not needed for the frozen bound, which uses rotated frames.", ROUTE),
    ("PE-P2C2", "PE-CLA2", "applicable_to", "Any finite growth constant is enough once the colour net is fine; the sharp rank-two constant is then not needed. Analytical, see the crosswalk.", ROUTE),
    ("PE-RWEX1", "PE-CLA2", "applicable_to", "potential_ge is V >= V_n for every unit colour vector.", ROUTE),
    ("A-01", "PE-CLA2", "applicable_to", "The form identity on the full smooth core, valid for cut-off states that are not gauge invariant.", ROUTE),
    ("AN-CONFINE-NOV23", "PE-CLA2", "applicable_to", "Independent earlier route to the same estimate, with one constant for all these types. A derivation, conditional on its interfaces; the Lean proof does not use it.", REVIEW),
    ("PE-GM5E7", "PE-CLA2", "limits", "Its partition must be gauge invariant. Fixed-colour cells are not.", ROUTE)]]
for r in relations:  # evidence of a relation must be pinned even if no record cites it
    pin(r["evidence"])
frontier = [{"id": i, "classification": c, "role": r, "note": n} for i, c, r, n in [
    ("PE-CLA2", "ESTABLISHED", "active donor", "CLA2 GREEN, on the smooth core."),
    ("PE-CLA3", "ESTABLISHED", "active donor", "CLA3 GREEN: the form closed from the heavy core functions."),
    ("PE-CLA4", "ESTABLISHED", "active donor", "CLA4 GREEN: eigenvectors of the original Hamiltonian."),
    ("PE-CLA5", "ESTABLISHED", "active donor", "CLA5 GREEN: rotation-invariant bound states; transfer by charges."),
    ("PE-RIS1", "ESTABLISHED", "active donor", "RIS1 GREEN: the spectrum of H on rotation-invariant states is [0, infinity)."),
    ("PE-EPW1", "ESTABLISHED", "active donor", "EPW1 GREEN: the spectrum of H on each space W_m is [0, infinity)."),
    ("PE-ODS1", "ESTABLISHED", "active donor", "ODS1 GREEN: discrete positive spectrum on S_l for every odd l > 0."),
    ("PE-SEC1", "ESTABLISHED", "active donor", "SEC1 GREEN: whole sectors (l,0,0,0), spectrum [0, infinity) for even l, discrete and positive for odd l, orthogonal."),
    ("PE-DPO1", "ESTABLISHED", "active donor", "DPO1 GREEN: heavy and odd types generate a reducing space with discrete positive spectrum; complement [0, infinity); one bound for all odd sectors."),
    ("AN-MULTIPLET-LABELS", "INTEGRATION_REQUIRED", "next step", "Every even label, 0 included: analytical proof read and corrected; Lean in three stages, obligation first. No gate prepared."),
    ("PE-CLA7", "ESTABLISHED", "active donor", "CLA7 GREEN: H is discrete on the space generated by the charges from the heavy sector."),
    ("PE-CLA6", "ESTABLISHED", "active donor", "CLA6 GREEN: the spectrum of H is [0, infinity)."),
    ("KN-LOW-TYPES", "SCIENTIFICALLY_OPEN", "open", "What the partner argument leaves: scattering multiplets, and any zero mode."),
    ("KN-O5-NATIVE", "INTEGRATION_REQUIRED", "deferred", "Only open premise of the conditional existence theorem."),
    ("PE-EXIST", "SCIENTIFICALLY_OPEN", "endpoint", "Audited computer-assisted argument. No integrated native theorem."),
    ("PE-FIXED52-BW", "ESTABLISHED", "active donor", "Existence given the seven O5 identities."),
    ("PE-FIXED52-BX", "ESTABLISHED", "active donor", "Weakest scalar endpoint."),
    ("PE-ZMI1", "ESTABLISHED", "active donor", "Zero modes are rotation invariant."),
    ("PE-CELL1", "ESTABLISHED", "active donor", "Closed anticommutators and compactness."),
    ("KN-INDEPENDENT-ARITH", "INTEGRATION_REQUIRED", "confidence track", "Independent arithmetic certification remains separate.")]]
alt = [{"id": "fixed52-o5-dec23", "target": "PE-EXIST", "status": "PROPOSED_ANALYTICAL_ROUTE", "scope": "Conditional route: FIXED52-BW plus the seven O5 identities in native Lean. O5 is open natively.",
        "requires": ["PE-FIXED52-BW", "KN-O5-NATIVE"], "evidence": [pin(O5), by_run[50716249847]["receipt"]]}]
mutable = sorted({p for p in pins if p.startswith(CA)})
out = {"schema": "rska-reuse-v7", "baseline": base, "scope": "Generated by housekeeping-20261223/tools/build_network_v7.py. Receipt-backed gates after FIXED52-AR R2, the December 24 frontier, and donors not cited by it. Editorial relations carry no implication of proof.",
       "mutable_paths": mutable, "pins": dict(sorted(pins.items())), "records": records, "relations": relations, "frontier": frontier, "alternatives": alt}
(ROOT / "research/maintenance/rska-pilot/network-v7.json").write_text(json.dumps(out, indent=1, ensure_ascii=False) + "\n")
print("records", len(records), "strict", sum(r["status"] == "INTEGRATED_STRICT" for r in records), "pins", len(pins), "RED attempts", sum(len(r.get("red_history", [])) for r in records), "roots", sum(len(r["named_roots"]) for r in records))
for r in records:
    if not r["named_roots"] and r["status"] == "INTEGRATED_STRICT":
        print("no roots", r["id"])
