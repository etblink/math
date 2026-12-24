"""CLA1 qualifier: the frozen bound of Claim A for a whole rotation type at one slice of the original SU(2) smooth core.

Modes (each ends with one marker line BFSS_CLA1_<MODE>_PASS):
  preflight OUT  pins the thirteen modules (three already GREEN as ZMR1, rebuilt here) and the five OAI donors by Git blob, scans for
                 sorry/admit/native_decide/axiom/implemented_by/extern, checks import discipline.
  oai OUT        lake-builds the donor targets from source.
  build OUT      strict compile, stock leanchecker replay, standard axioms only, key roots present, lean/ unchanged.

What GREEN qualifies: CLA1_CONTRACT_2026_12_23.md. Not Claim A itself; no gap, existence, uniqueness or physical claim.
Structure adapted from qualify_zmi1.py (GREEN, run 51480186595).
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
MODULES = [("RotationMultiplier", "zero-modes-20261223/lean", "c64e78f845cf22ea6ee114e0a362933c00f27942"),
           ("RotationAlgebra", "zero-modes-20261223/lean", "b32780a586cdd3ed0ca2117ddeaf4697d06effc7"),
           ("CoreRotation", "zero-modes-20261223/lean", "eafa8e076c344ab75db6484bbfac7bdd682f0843"),
           ("WeightRestriction", "claim-a-20261223/lean", "20baf2ceb8718ef82cf8e4fd69059a37df35f1ca"),
           ("CompressionBound", "claim-a-20261223/lean", "2be6fcd83f5623142a17fda0e65c4de6cab7148d"),
           ("FrozenInequality", "claim-a-20261223/lean", "209f3b825312f8b6b582f5fb388c533c0312edac"),
           ("FrozenForm", "claim-a-20261223/lean", "346e5ebe4a91b6bc04c410dc642a36bdcb522fe0"),
           ("FrozenSource", "claim-a-20261223/lean", "025d26d7c75e662d22e048d5a624f6b0f630a420"),
           ("SliceBound", "claim-a-20261223/lean", "9eed6aac4c848a058ff96de822accbcc58857b15"),
           ("GeneratorRelations", "claim-a-20261223/lean", "c05556568cdbe0ea1dce037e668a513371f78e64"),
           ("TypeBound", "claim-a-20261223/lean", "c552b29c2ff951ff0fece036eb1d2d35443c3f59"),
           ("SliceTypeBound", "claim-a-20261223/lean", "7a29b01dde9f0234552d8753663abf58da9a7251"),
           ("SliceField", "claim-a-20261223/lean", "4c6de43dcbfb9c1bc27673c75f082951bc041846")]
DONORS = [("OAI.MathematicalPhysics.BFSS.GammaWords", "d12051e70de679f5458dbd456667a32c7b407ce4"),
          (K + "OperatorDependencies.SU2BFSSPhysicalDomainL6G4AOriginalCoreCalculusProbe", "f28dd1e283ce824b406acd15529c2e101c844814"),
          ("OAI.MathematicalPhysics.BFSS.Cutoffs", "7fe937b9af79f4ea7a8f994fa37d510608464c2b"),
          ("OAI.MathematicalPhysics.BFSS.FermionQuantization", "c6b72d030225c707ef54f5285a18a7a8175ee280"),
          (K + "IBIG1BOriginalSignedCross", "b42291fe0aa5f8b22a31bad19b9de5c775372a71")]
KEY_ROOTS = {
    "RotationMultiplier": ["FCP.RotationMultiplier.contraction"],
    "RotationAlgebra": ["FCP.RotationAlgebra.rotation_multiplier"],
    "CoreRotation": ["FCP.CoreRotation.core_relations"],
    "WeightRestriction": ["FCP.WeightRestriction.generated_eq", "FCP.WeightRestriction.intertwiner_eq_zero"],
    "CompressionBound": ["FCP.CompressionBound.exists_weight_vector", "FCP.CompressionBound.form_bound"],
    "FrozenInequality": ["FCP.FrozenInequality.coordinate_bound", "FCP.FrozenInequality.plane_bound", "FCP.FrozenInequality.quad_projection_nonneg", "FCP.FrozenInequality.quad_antisymmetric_bound", "FCP.FrozenInequality.OneBody.P_trace", "FCP.FrozenInequality.fermion_bound"],
    "FrozenForm": ["FCP.FrozenForm.colour_bound", "FCP.FrozenForm.frozen_form_bound"],
    "FrozenSource": ["FCP.FrozenSource.oneBody", "FCP.FrozenSource.oneBody_trace", "FCP.FrozenSource.fermionField_rankOne", "FCP.FrozenSource.paired_structureConstant"],
    "SliceBound": ["FCP.SliceBound.sym_momentum", "FCP.SliceBound.rotation_pairing", "FCP.SliceBound.assembled_bound", "FCP.SliceBound.slice_frozen_bound"],
    "GeneratorRelations": ["FCP.GeneratorRelations.gen_commutator_ne", "FCP.GeneratorRelations.square_commute", "FCP.GeneratorRelations.fermion_commute"],
    "TypeBound": ["FCP.TypeBound.type_bound"],
    "SliceTypeBound": ["FCP.SliceTypeBound.gen_rotations", "FCP.SliceTypeBound.frozenH_commute", "FCP.SliceTypeBound.frozenH_energy", "FCP.SliceTypeBound.assembled_type_bound", "FCP.SliceTypeBound.slice_type_bound"],
    "SliceField": ["FCP.SliceField.quad_eq_field", "FCP.SliceField.frozenEnergy_type_bound"],
}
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
                assert imp.startswith("Mathlib."), (m, imp)
        for n in KEY_ROOTS[m]:
            assert f"#print axioms {n.split('.', 2)[2]}" in text, n
    (out / "cla1-pins.json").write_text(json.dumps({"modules": MODULES, "donors": DONORS,
                                                      "key_roots": KEY_ROOTS}, indent=1))
    print("BFSS_CLA1_PREFLIGHT_PASS")


def oai(out):
    r = subprocess.run(["timeout", "7200s", "lake", "build", *[d for d, _ in DONORS]], cwd=LEAN,
                       capture_output=True, text=True)
    (out / "oai-build.log").write_text(r.stdout + r.stderr)
    assert r.returncode == 0, (r.stdout + r.stderr)[-4000:]
    for d, _ in DONORS:
        assert (LEAN / BIN / (d.replace(".", "/") + ".olean")).is_file(), d
    print("BFSS_CLA1_OAI_PASS")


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
        print(f"MODULE {m} PASS secs={summary['modules'][m]['seconds']} roots={len(roots)}", flush=True)
    subprocess.run(["git", "diff", "--exit-code", "HEAD", "--", "lean"], cwd=ROOT, check=True)
    (out / "cla1-summary.json").write_text(json.dumps(summary, indent=1))
    print("BFSS_CLA1_BUILD_PASS")


if __name__ == "__main__":
    mode, out = sys.argv[1], Path(sys.argv[2]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    {"preflight": preflight, "oai": oai, "build": build}[mode](out)
