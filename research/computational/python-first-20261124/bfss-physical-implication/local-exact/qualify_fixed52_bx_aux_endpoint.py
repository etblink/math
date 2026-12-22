"""FIXED52 BX qualifier: weakest-statement endpoint (A-only margin), independent of O5.

Modes (each ends with one marker line BFSS_FIXED52_BX_<MODE>_PASS):
  preflight OUT  pins the candidate candidates/BFSSFixed52AuxMarginEndpoint.lean and the reused BW
                 qualifier by Git blob, scans the candidate for sorry/admit/native_decide/axiom/
                 implemented_by/extern, and requires its only import to be
                 diagnostics.BFSSFixed52CombinedEndpoint (the qualified BU consumer).
  oai OUT        BW's oai mode unchanged: lake-builds the same 57 OAI source targets.
  restore OUT    BW's restore mode unchanged: custody-checks BU run 50520343201 / job 155884079610 /
                 artifact 17327040900 and builds the merged search root (no path in both trees).
  build OUT      compiles the one candidate module with -DElab.async=false -DautoImplicit=false
                 -DwarningAsError=true against the merged root, replays it with stock leanchecker,
                 requires every #print axioms root to use only propext, Classical.choice, Quot.sound,
                 requires the five key roots, and checks the lean tree is unchanged.

What GREEN qualifies: aux_margin_nonzero_kernel and aux_rational_margin_nonzero_kernel. If
regulatedHardyConstant * literalA < literalMass (or 66 * literalA < 25 * literalMass), the original
minimal physical normalized Hamiltonian has a nonzero normalizable zero-energy vector. No hypothesis
on literalH. The margin itself and the O5 identities are NOT qualified by this gate.
"""
import hashlib, json, re, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
L = ROOT / "research/computational/python-first-20261124/bfss-physical-implication/local-exact"
CAND = L / "candidates"
LEAN = ROOT / "lean"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = "-DElab.async=false -DautoImplicit=false -DwarningAsError=true"

MODULE, MODULE_PIN = "BFSSFixed52AuxMarginEndpoint", "5a40b5984d2125b625c14a6051db6985641d62eb"
BW_QUALIFIER_PIN = "490347e76def7ff720565a44223188688db7742e"
IMPORTS = ["diagnostics.BFSSFixed52CombinedEndpoint"]
NS = "FCP.BFSSFixed52AuxMarginEndpoint."
KEY_ROOTS = [NS + n for n in ("literal_kernel_at", "small_regulator_step", "aux_margin_nonzero_kernel",
                              "aux_rational_margin_nonzero_kernel", "quarter_margin_implies_aux")]
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|implemented_by|extern)\b|^\s*axiom\s", re.M)


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def bw():
    data = (L / "qualify_fixed52_bw.py").read_bytes()
    assert blob(data) == BW_QUALIFIER_PIN, ("BW qualifier changed", blob(data))
    sys.path.insert(0, str(L))
    import qualify_fixed52_bw
    return qualify_fixed52_bw


def preflight(out):
    data = (CAND / f"{MODULE}.lean").read_bytes()
    assert blob(data) == MODULE_PIN, (MODULE, blob(data))
    text = data.decode()
    assert not FORBIDDEN.search(re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)), MODULE
    assert re.findall(r"^import (\S+)", text, re.M) == IMPORTS, re.findall(r"^import (\S+)", text, re.M)
    for n in KEY_ROOTS:
        assert f"#print axioms {n.removeprefix(NS)}" in text, n
    q = bw()
    assert "diagnostics.BFSSFixed52CombinedEndpoint" in q.DIAGNOSTICS
    for t in q.OAI_TARGETS:
        assert (LEAN / (t.replace(".", "/") + ".lean")).is_file(), t
    (out / "bx-pins.json").write_text(json.dumps({"module": [MODULE, MODULE_PIN],
        "bw_qualifier": BW_QUALIFIER_PIN, "imports": IMPORTS, "key_roots": KEY_ROOTS}, indent=1))
    print("BFSS_FIXED52_BX_PREFLIGHT_PASS")


def oai(out):
    bw().oai(out)
    print("BFSS_FIXED52_BX_OAI_PASS")


def restore(out):
    bw().restore(out)
    print("BFSS_FIXED52_BX_RESTORE_PASS")


def build(out):
    obj, logs, root = out / "olean", out / "logs", out / "root"
    assert (root / "diagnostics" / "BFSSFixed52CombinedEndpoint.olean").exists()
    obj.mkdir(parents=True, exist_ok=True)
    logs.mkdir(exist_ok=True)
    src = CAND / f"{MODULE}.lean"
    assert blob(src.read_bytes()) == MODULE_PIN
    path = f"{root}:$LEAN_PATH:{obj}"
    start = time.time()
    cmd = f'LEAN_PATH="{path}" lean -R "{CAND}" {FLAGS} -o "{obj}/{MODULE}.olean" "{src}"'
    c = subprocess.run(["lake", "env", "bash", "-c", cmd], cwd=LEAN, capture_output=True, text=True, timeout=3600)
    (logs / f"{MODULE}.compile.log").write_text(c.stdout + c.stderr)
    assert c.returncode == 0 and (obj / f"{MODULE}.olean").is_file(), (c.stdout + c.stderr)[-3000:]
    compile_secs = round(time.time() - start)
    r = subprocess.run(["lake", "env", "bash", "-c", f'LEAN_PATH="{path}" leanchecker -v "{MODULE}"'],
                       cwd=LEAN, capture_output=True, text=True, timeout=3600)
    (logs / f"{MODULE}.replay.log").write_text(r.stdout + r.stderr)
    assert r.returncode == 0 and f"replaying {MODULE}" in r.stdout + r.stderr, (r.stdout + r.stderr)[-3000:]
    text = (c.stdout + c.stderr).replace("\n", " ")
    roots = {n: [x.strip() for x in a.split(",") if x.strip()]
             for n, a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)}
    roots.update({n: [] for n in re.findall(r"'([^']+)' does not depend on any axioms", text)})
    for n, ax in roots.items():
        assert set(ax) <= STANDARD, (n, ax)
    for n in KEY_ROOTS:
        assert n in roots, n
    subprocess.run(["git", "diff", "--exit-code", "HEAD", "--", "lean"], cwd=ROOT, check=True)
    summary = {"module": MODULE, "source_blob": MODULE_PIN,
               "olean_sha256": sha((obj / f"{MODULE}.olean").read_bytes()),
               "compile_seconds": compile_secs, "total_seconds": round(time.time() - start),
               "roots": roots, "key_roots": KEY_ROOTS}
    (out / "bx-summary.json").write_text(json.dumps(summary, indent=1))
    print(f"MODULE {MODULE} PASS secs={summary['total_seconds']} roots={len(roots)}", flush=True)
    print("BFSS_FIXED52_BX_BUILD_PASS")


if __name__ == "__main__":
    mode, out = sys.argv[1], Path(sys.argv[2]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    {"preflight": preflight, "oai": oai, "restore": restore, "build": build}[mode](out)
