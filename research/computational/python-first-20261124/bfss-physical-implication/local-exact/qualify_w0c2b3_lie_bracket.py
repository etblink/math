"""W0C2B3 qualifier: unconditional original skew-K Lie bracket and the four W0C2B2 roots.

Modes (each ends with one marker line BFSS_W0C2B3_<MODE>_PASS):
  preflight OUT  pins NativeBracket, W0C2LieBracket and the consumer W0C2LieBracketConsumer by Git blob, pins the
                 four OAI donors (LB1C1, W0C2B0N, W0C2A, W0C2B1 R2) by blob, scans for sorry/admit/native_decide/
                 axiom/implemented_by/extern, and checks import discipline.
  oai OUT        lake-builds the four donor targets from source.
  build OUT      compiles the three modules with -DElab.async=false -DautoImplicit=false -DwarningAsError=true,
                 replays each with stock leanchecker, requires every #print axioms root to use only propext,
                 Classical.choice, Quot.sound, requires the key roots, and checks lean/ is unchanged.

What GREEN qualifies: [K(A), K(B)] = K(AB - BA) for the original Source48 bivector operators on Fermion 2, for
transpose-skew A and arbitrary real B; W0C2A's exact defect is zero; the four frozen W0C2B2 roots. No physical claim.
"""
import hashlib, json, re, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
L = ROOT / "research/computational/python-first-20261124/bfss-physical-implication/local-exact"
D = L / "native_uniqueness"
LEAN = ROOT / "lean"
K = "OAI.MathematicalPhysics.BFSS.Contrib.Kotler."
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = "-DElab.async=false -DautoImplicit=false -DwarningAsError=true"
BIN = ".lake/build/lib/lean/"

MODULES = [("NativeBracket", "3ef6b2542807ec31b0be81d27bddcd105bb3dad0"), ("W0C2LieBracket", "c46f79076da087f6438e97c87c72c59dcb00fe7d"), ("W0C2LieBracketConsumer", "82bb26fbdb1581c37d8f4a1f9d25fe16eca28a16")]
DONORS = [(K + "P3M4LB1C1OriginalSource48SkewKMajoranaCovariance", "c2e7a7c665121283cde13ae5dabc183362b6b420"),
          (K + "P3M4W0C2B0NOriginalSource48RealComplexCoefficientAdapter", "c5841055363a6eef713f35e568409dd2fa2b6c9e"),
          (K + "P3M4W0C2AOriginalBivectorLieDefectTraceBridge", "51c4b4ab238bcc0f897822a7da4d9fc74dfd55fb"),
          (K + "P3M4W0C2B1OriginalFockJacobiCovarianceActionR2", "861628fe6322c919bee87e493e1e629d48bfa8bb")]
W = "FCP.W0C2LieBracket."
KEY_ROOTS = {
    "NativeBracket": ["FCP.NativeBracket.Kf_bracket", "FCP.NativeBracket.bivectorK_bracket"],
    "W0C2LieBracket": [W + n for n in ("originalSource48K_lieBracket", "originalSource48K_lieDefect_eq_zero",
                                       "originalSource48K_skew_complex_gamma_covariance",
                                       "originalSource48K_skew_bracket_complex_gamma_covariance",
                                       "originalSource48K_lieDefect_gamma_commutator_zero",
                                       "originalSource48K_lieDefect_gamma_central", "lieBracket_via_W0C2A")],
    "W0C2LieBracketConsumer": ["FCP.W0C2LieBracketConsumer." + n
                               for n in ("bracket", "defect_zero", "defect_central", "control_zero")],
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
    (out / "w0c2b3-pins.json").write_text(json.dumps({"modules": MODULES, "donors": DONORS,
                                                      "key_roots": KEY_ROOTS}, indent=1))
    print("BFSS_W0C2B3_PREFLIGHT_PASS")


def oai(out):
    r = subprocess.run(["timeout", "7200s", "lake", "build", *[d for d, _ in DONORS]], cwd=LEAN,
                       capture_output=True, text=True)
    (out / "oai-build.log").write_text(r.stdout + r.stderr)
    assert r.returncode == 0, (r.stdout + r.stderr)[-4000:]
    for d, _ in DONORS:
        assert (LEAN / BIN / (d.replace(".", "/") + ".olean")).is_file(), d
    print("BFSS_W0C2B3_OAI_PASS")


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
    (out / "w0c2b3-summary.json").write_text(json.dumps(summary, indent=1))
    print("BFSS_W0C2B3_BUILD_PASS")


if __name__ == "__main__":
    mode, out = sys.argv[1], Path(sys.argv[2]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    {"preflight": preflight, "oai": oai, "build": build}[mode](out)
