"""CELL1 qualifier: closed-operator anticommutation of the sixteen physical charges, 256-divisibility of
finite-dimensional positive eigenspaces, and L2 compactness from a confining (in particular linear) moment.

Modes (each ends with one marker line BFSS_CELL1_<MODE>_PASS):
  preflight OUT  pins the four modules and the three OAI donors by Git blob, scans for sorry/admit/native_decide/axiom/
                 implemented_by/extern, checks import discipline.
  oai OUT        lake-builds the three donor targets from source.
  build OUT      strict compile, stock leanchecker replay, standard axioms only, key roots present, lean/ unchanged.

MixedAnticommutators is the module qualified by RWEX1 (run 51435670941), recompiled byte-identically, not a new claim.
What GREEN qualifies: CELL1_CONTRACT_2026_12_23.md, table of roots. No sector, confinement, Spin(9), existence or
physical claim. Structure adapted from qualify_rwex1.py (GREEN, run 51435670941).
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
           ("LinearMomentCompactness", "colour-cell-20261223/lean", "9f9dfc3543df2ef3bd0dee661a86286396db6e1e")]
DONORS = [(K + "BFSSCSQE0b0WeightedSquareTransport", "97a3ab17b48be14fb13a6fd72cea97f1732e475c"),
          (K + "BFSSCSQF2OriginalCommonSquare", "ca2776b68a78a9306d3143743316bc258b7b889c"),
          ("OAI.MathematicalPhysics.BFSS.FormCompactness", "f0264994e3a212011316206f74287aac8e32e99a")]
KEY_ROOTS = {
    "MixedAnticommutators": ["FCP.MixedAnticommutators.mixed_anticommutator"],
    "CliffordDimension": ["FCP.CliffordDimension.clifford_dvd"],
    "ClosedMultiplet": ["FCP.ClosedMultiplet." + n for n in (
        "closed_mixed_pairing", "closed_anticommute", "output_mem_domain", "eigenspace_dvd")],
    "LinearMomentCompactness": ["FCP.LinearMomentCompactness." + n for n in (
        "core_confining_totallyBounded", "closure_confining_totallyBounded", "linear_moment_totallyBounded")],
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
    (out / "cell1-pins.json").write_text(json.dumps({"modules": MODULES, "donors": DONORS,
                                                      "key_roots": KEY_ROOTS}, indent=1))
    print("BFSS_CELL1_PREFLIGHT_PASS")


def oai(out):
    r = subprocess.run(["timeout", "7200s", "lake", "build", *[d for d, _ in DONORS]], cwd=LEAN,
                       capture_output=True, text=True)
    (out / "oai-build.log").write_text(r.stdout + r.stderr)
    assert r.returncode == 0, (r.stdout + r.stderr)[-4000:]
    for d, _ in DONORS:
        assert (LEAN / BIN / (d.replace(".", "/") + ".olean")).is_file(), d
    print("BFSS_CELL1_OAI_PASS")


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
    (out / "cell1-summary.json").write_text(json.dumps(summary, indent=1))
    print("BFSS_CELL1_BUILD_PASS")


if __name__ == "__main__":
    mode, out = sys.argv[1], Path(sys.argv[2]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    {"preflight": preflight, "oai": oai, "build": build}[mode](out)
