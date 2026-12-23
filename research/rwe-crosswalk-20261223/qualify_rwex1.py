"""RWEX1 qualifier: classical rotational energy bound, its source binding, the in-plane mode map and the mixed
supercharge anticommutators on the physical smooth core.

Modes (each ends with one marker line BFSS_RWEX1_<MODE>_PASS):
  preflight OUT  pins the four modules and the three OAI donors (P2C0 binding, G1A paired data, CSQ-E0b0) by Git blob,
                 scans for sorry/admit/native_decide/axiom/implemented_by/extern, checks import discipline.
  oai OUT        lake-builds the three donor targets from source.
  build OUT      strict compile, stock leanchecker replay, standard axioms only, key roots present, lean/ unchanged.

What GREEN qualifies: contract RWEX1_CONTRACT_2026_12_23.md, table of roots. Classical inequality, two ODEs, one
core identity. No quantum spectral, closed-domain, confinement or physical claim.
Structure adapted from qualify_w0c2b3_lie_bracket.py (GREEN, run 51220489437).
"""
import hashlib, json, re, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
D = Path(__file__).resolve().parent / "lean"
LEAN = ROOT / "lean"
K = "OAI.MathematicalPhysics.BFSS.Contrib.Kotler."
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = "-DElab.async=false -DautoImplicit=false -DwarningAsError=true"
BIN = ".lake/build/lib/lean/"

MODULES = [("RotationalEnergyBound", "d6db30924e6da802e43e19af58eb065d77f23624"),
           ("RotationalSourceBinding", "81fe17e82aeecf452562131503484ee836ef3854"),
           ("TangentialMode", "4abc3421ecaab178fc1e2b4d008a39f52d42b8ea"),
           ("MixedAnticommutators", "421ce7846feed5395328ad496f3a1579920be8bc")]
DONORS = [(K + "BFSSP2C0OriginalPauliPotentialBinding", "3a2aa136e97bb907ac0d36a7b1559523f42c4d14"),
          (K + "OperatorDependencies.SU2BFSSG1APairedThetaProbe", "152204ef15a6569534e0503824a697cb9ae8e4ce"),
          (K + "BFSSCSQE0b0WeightedSquareTransport", "97a3ab17b48be14fb13a6fd72cea97f1732e475c")]
KEY_ROOTS = {
    "RotationalEnergyBound": ["FCP.RotationalEnergyBound." + n for n in (
        "rotational_bound", "normalForm_card_le_three", "rotational_bound_normalForm", "rotational_bound_three",
        "rotational_bound_sharp")],
    "RotationalSourceBinding": ["FCP.RotationalSourceBinding." + n for n in (
        "source_potential", "source_rotational_bound")],
    "TangentialMode": ["FCP.TangentialMode." + n for n in ("tangential_solution", "wronskian_scaling")],
    "MixedAnticommutators": ["FCP.MixedAnticommutators." + n for n in ("mixed_of_weighted", "mixed_anticommutator")],
}
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|implemented_by|extern)\b|^\s*axiom\s", re.M)


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def preflight(out):
    names = [m for m, _ in MODULES]
    donors = [d for d, _ in DONORS]
    for d, pin in DONORS:
        assert blob((LEAN / (d.replace(".", "/") + ".lean")).read_bytes()) == pin, d
    for m, pin in MODULES:
        data = (D / f"{m}.lean").read_bytes()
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
    (out / "rwex1-pins.json").write_text(json.dumps({"modules": MODULES, "donors": DONORS,
                                                      "key_roots": KEY_ROOTS}, indent=1))
    print("BFSS_RWEX1_PREFLIGHT_PASS")


def oai(out):
    r = subprocess.run(["timeout", "7200s", "lake", "build", *[d for d, _ in DONORS]], cwd=LEAN,
                       capture_output=True, text=True)
    (out / "oai-build.log").write_text(r.stdout + r.stderr)
    assert r.returncode == 0, (r.stdout + r.stderr)[-4000:]
    for d, _ in DONORS:
        assert (LEAN / BIN / (d.replace(".", "/") + ".olean")).is_file(), d
    print("BFSS_RWEX1_OAI_PASS")


def build(out):
    obj, logs = out / "olean", out / "logs"
    obj.mkdir(parents=True, exist_ok=True)
    logs.mkdir(exist_ok=True)
    summary = {"modules": {}, "roots": {}}
    path = f"$LEAN_PATH:{obj}"
    for m, pin in MODULES:
        src = D / f"{m}.lean"
        assert blob(src.read_bytes()) == pin, m
        start = time.time()
        cmd = f'LEAN_PATH="{path}" lean -R "{D}" {FLAGS} -o "{obj}/{m}.olean" "{src}"'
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
    (out / "rwex1-summary.json").write_text(json.dumps(summary, indent=1))
    print("BFSS_RWEX1_BUILD_PASS")


if __name__ == "__main__":
    mode, out = sys.argv[1], Path(sys.argv[2]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    {"preflight": preflight, "oai": oai, "build": build}[mode](out)
