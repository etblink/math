"""ZMI1 qualifier: every zero mode of the original physical SU(2) Hamiltonian is rotation invariant, with the cut-off
estimate for every SU(N) on which it rests.

Modes (each ends with one marker line BFSS_ZMI1_<MODE>_PASS):
  preflight OUT  pins the nine modules (four already GREEN as ZMR1, rebuilt here) and the six OAI donors by Git blob, scans for
                 sorry/admit/native_decide/axiom/implemented_by/extern, checks import discipline.
  oai OUT        lake-builds the donor targets from source.
  build OUT      strict compile, stock leanchecker replay, standard axioms only, key roots present, lean/ unchanged.

What GREEN qualifies: ZMI1_CONTRACT_2026_12_23.md, table of roots. No existence, uniqueness, gap, sector or physical claim.
Structure adapted from qualify_zmr1.py (GREEN, run 51471375077).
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
           ("CutoffIdentity", "zero-modes-20261223/lean", "d62ede8397af9992ac08fa82d0a49b4238751852"),
           ("MultiplierSize", "zero-modes-20261223/lean", "8dfcc5cfa57b933a5b4a42500ec629c6f26e4faa"),
           ("CoreEstimate", "zero-modes-20261223/lean", "ddba8385c66c895f034342d0689b2397265583bb"),
           ("WeakRotation", "zero-modes-20261223/lean", "aadf14e10dcd84afd15d4d430d8663a9228bdb16"),
           ("PairingDerivative", "zero-modes-20261223/lean", "15173b92bc5ec46607697b00da32b62d1aa38644"),
           ("ZeroModeInvariance", "zero-modes-20261223/lean", "868566680eb8e2bc2b3121bd3d2860ac812a61c0")]
DONORS = [("OAI.MathematicalPhysics.BFSS.GammaWords", "d12051e70de679f5458dbd456667a32c7b407ce4"),
          (K + "OperatorDependencies.SU2BFSSPhysicalDomainL6G4AOriginalCoreCalculusProbe",
           "f28dd1e283ce824b406acd15529c2e101c844814"),
          ("OAI.MathematicalPhysics.BFSS.Cutoffs", "7fe937b9af79f4ea7a8f994fa37d510608464c2b"),
          (K + "BFSSCSQF2OriginalCommonSquare",
           "ca2776b68a78a9306d3143743316bc258b7b889c"),
          (K + "P3AuxHardyG18HBD33PairedRotationHaarProjection",
           "b0038aaaebd99a6217b90d665b4d605fcde74bea"),
          (K + "P3AuxHardyG18HBD67BHighestSpinorCoreGenerator",
           "3f2a121742ceef1c8d95caef74b50995868996e7")]
KEY_ROOTS = {
    "RotationMultiplier": ["FCP.RotationMultiplier." + n for n in (
        "multiplier_first", "multiplier_second", "multiplier_other", "trace_kinetic", "trace_potential", "contraction")],
    "RotationAlgebra": ["FCP.RotationAlgebra." + n for n in (
        "rotation_eq_anticommutators", "rotation_charge", "rotation_multiplier")],
    "CoreRotation": ["FCP.CoreRotation." + n for n in (
        "core_relations", "charge_eq", "rotation_eq_charge_anticommutators", "rotation_charge_commutator",
        "rotation_multiplier_commutator")],
    "CutoffIdentity": ["FCP.CutoffIdentity.cutoff_identity"],
    "MultiplierSize": ["FCP.MultiplierSize." + n for n in (
        "multiplier_size", "rotationMultiplier_apply", "rotationMultiplier_bound", "rotationMultiplier_symmetric", "rotation_symmetric")],
    "CoreEstimate": ["FCP.CoreEstimate." + n for n in (
        "rotation_apply", "rotation_realCutoff", "cutoff_estimate")],
    "WeakRotation": ["FCP.WeakRotation." + n for n in (
        "radialCutoff_scale_bound", "weak_rotation_zero", "closedGraph_weak_rotation_zero")],
    "PairingDerivative": ["FCP.PairingDerivative." + n for n in (
        "pairing_hasDerivAt", "pairing_constant")],
    "ZeroModeInvariance": ["FCP.ZeroModeInvariance." + n for n in (
        "generator_eq", "group_fixed", "zero_mode_graph", "zero_mode_rotation_invariant")],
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
            assert f"#print axioms {n.rsplit('.', 1)[1]}" in text, n
    (out / "zmi1-pins.json").write_text(json.dumps({"modules": MODULES, "donors": DONORS,
                                                      "key_roots": KEY_ROOTS}, indent=1))
    print("BFSS_ZMI1_PREFLIGHT_PASS")


def oai(out):
    r = subprocess.run(["timeout", "7200s", "lake", "build", *[d for d, _ in DONORS]], cwd=LEAN,
                       capture_output=True, text=True)
    (out / "oai-build.log").write_text(r.stdout + r.stderr)
    assert r.returncode == 0, (r.stdout + r.stderr)[-4000:]
    for d, _ in DONORS:
        assert (LEAN / BIN / (d.replace(".", "/") + ".olean")).is_file(), d
    print("BFSS_ZMI1_OAI_PASS")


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
    (out / "zmi1-summary.json").write_text(json.dumps(summary, indent=1))
    print("BFSS_ZMI1_BUILD_PASS")


if __name__ == "__main__":
    mode, out = sys.argv[1], Path(sys.argv[2]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    {"preflight": preflight, "oai": oai, "build": build}[mode](out)
