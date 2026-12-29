"""Local strict compile of the five candidate files and of their donor closure from this checkout. Not a qualifier; it changes nothing in the repository.

    python3 replay_local.py MATHLIB LEAN_BIN OBJ [--check]

MATHLIB   checkout of leanprover-community/mathlib4 at the revision of lean/lake-manifest.json, after `lake exe cache get`
LEAN_BIN  bin directory of the toolchain of lean/lean-toolchain
OBJ       output directory for .olean files (reused if present; use an empty one for a clean replay)
--check   also run the stock leanchecker on the five candidate files
Donors are compiled without warningAsError (as sources pinned elsewhere); the candidate files with -DwarningAsError=true. Two workers.
"""
import hashlib, json, os, re, subprocess, sys, threading, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
MINE = ["MixedAlgebra", "MixedWeights", "MixedVectors", "MixedType", "MixedTypeCore"]
DIRS = ["research/multiplets-claude-20261228/lean", "research/zero-modes-20261223/lean", "research/claim-a-20261223/lean", "research/invariant-spectrum-20261225/supplement", "research/rwe-crosswalk-20261223/lean"]
ml, lean, obj = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(sys.argv[3]).resolve()
loc = {f.stem: f for d in reversed(DIRS) for f in (ROOT / d).glob("*.lean")}
seen, order, deps = {}, [], {}


def visit(m):
    if m in seen or m.split(".")[0] in ("Mathlib", "Batteries", "Lean"):
        return
    p = loc.get(m) or ROOT / "lean" / (m.replace(".", "/") + ".lean")
    assert p.exists(), m
    seen[m] = p
    deps[m] = [x.group(1) for x in map(re.compile(r"\s*(?:public )?import (?:all )?(\S+)").match, p.read_text().splitlines()) if x]
    for d in deps[m]:
        visit(d)
    order.append(m)


sys.setrecursionlimit(10000)
for m in MINE:
    visit(m)
env = dict(os.environ, PATH=f"{lean}:{os.environ['PATH']}", LEAN_PATH=":".join(map(str, [obj, ml / ".lake/build/lib/lean", *(p / ".lake/build/lib/lean" for p in (ml / ".lake/packages").iterdir())])))
ole = lambda m: obj / (m.replace(".", "/") + ".olean")
done, fail, busy, out, cv = {m for m in order if m not in MINE and ole(m).exists()}, set(), set(), {}, threading.Condition()


def work():
    while True:
        with cv:
            while True:
                left = [m for m in order if m not in done | fail | busy]
                if not left:
                    return
                bad = [m for m in left if any(d in fail for d in deps[m])]
                if bad:
                    fail.update(bad); continue
                ready = [m for m in left if all(d in done or d not in seen for d in deps[m])]
                if ready:
                    m = ready[0]; busy.add(m); break
                cv.wait()
        ole(m).parent.mkdir(parents=True, exist_ok=True)
        root = seen[m].parents[m.count(".")]
        cmd = [lean / "lean", "-R", root, "-DElab.async=false", "-DautoImplicit=false", *(["-DwarningAsError=true"] if m in MINE else []), "-o", str(ole(m)) + ".tmp", seen[m]]
        t, c = time.time(), subprocess.run(list(map(str, cmd)), env=env, capture_output=True, text=True, timeout=3000)
        with cv:
            busy.discard(m); out[m] = c.stdout + c.stderr
            if c.returncode == 0:
                os.rename(str(ole(m)) + ".tmp", ole(m)); done.add(m)
            else:
                fail.add(m); print(m, "FAIL\n", out[m][:3000])
            if m in MINE or len(done) % 25 == 0:
                print(f"{len(done)}/{len(order)} {m} {time.time() - t:.0f}s", flush=True)
            cv.notify_all()


T = [threading.Thread(target=work) for _ in range(2)]
[t.start() for t in T]; [t.join() for t in T]
assert not fail, fail
std, axioms = {"propext", "Classical.choice", "Quot.sound"}, {}
for m in MINE:
    for name, ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out[m]):
        axioms[name] = sorted(a.strip() for a in ax.split(","))
        assert set(axioms[name]) <= std, name
    txt = seen[m].read_text()
    assert not re.search(r"\b(sorry|admit|native_decide|implemented_by|extern|unsafe)\b|^\s*axiom\b", txt, re.M), m
rep = {"status": "LOCAL_PASS_NOT_QUALIFIED", "lean": subprocess.run([lean / "lean", "--version"], capture_output=True, text=True).stdout.strip(), "mathlib": subprocess.run(["git", "rev-parse", "HEAD"], cwd=ml, capture_output=True, text=True).stdout.strip(),
       "donor_modules": len(order) - len(MINE), "sources_sha256": {m: hashlib.sha256(seen[m].read_bytes()).hexdigest() for m in MINE}, "axioms": axioms}
if "--check" in sys.argv:
    rep["leanchecker"] = {}
    for m in MINE:
        c = subprocess.run([str(lean / "leanchecker"), "-v", m], env=env, capture_output=True, text=True)
        rep["leanchecker"][m] = c.returncode
        assert c.returncode == 0, c.stdout + c.stderr
print(json.dumps(rep, indent=1))
