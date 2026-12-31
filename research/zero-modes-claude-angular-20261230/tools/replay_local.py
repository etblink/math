"""Local strict compile of the candidate files of this directory. Not a qualifier; it changes nothing in the repository.

    python3 replay_local.py MATHLIB LEAN_BIN BU_ZIP OBJ [--check] [--controls]

MATHLIB     checkout of leanprover-community/mathlib4 at the revision of lean/lake-manifest.json, after `lake exe cache get`
LEAN_BIN    bin directory of the toolchain of lean/lean-toolchain
BU_ZIP      artifact 17327040900 of run 50520343201 (the archived BU build), read only. Its digest and all 6182 file digests are checked
OBJ         output directory, one root for the archive and for the new .olean files (reused if present; use an empty one for a clean replay)
--check     also run the stock leanchecker on the candidate files
--controls  also compile the altered statements of `controls()`; each must be rejected
--reuse     continue an interrupted replay: keep what OBJ/angular_replay_log.json records for the same source digests (files, checker, controls)
--minutes=N start nothing new after N minutes and stop (exit code 3); continue with --reuse

Everything the archive does not contain is compiled from this checkout. Modules that have no source in the checkout come only from the archive; the receipt lists those that
a compiled module imports directly. Other `diagnostics.X` have their source in LOCAL_EXACT as X.lean or BFSSFixed52X.lean.
Donors are compiled without warningAsError, the candidate files with it. Two workers; the candidate files need up to 6 GB each, seventeen donors of the
final consumer up to 11.4 GB (compiled alone).
"""
import hashlib, json, os, re, stat, subprocess, sys, tempfile, threading, time, zipfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path, PurePosixPath

ROOT, HERE = Path(__file__).resolve().parents[3], Path(__file__).resolve().parents[1]
MINE = "Modes PackOps TwoTab BlockForm TwoCol TwoArr TwoSum TwoEval TwoDot OneTab OneCol GenAct Forms FormSym PointForm HomPoly TauBeta PhiDer ItemNum KTab KOps Bench123 AngTables".split()
GEN = sorted(p.stem for p in (HERE / "lean").glob("Ang[0-9]*.lean"))                      # generated point files
MINE += GEN + "SecTB SecEnd".split() + [f"SecAg{a}{b}" for a in (0, 1) for b in range(1, 9)] + "SecAgreeTB CoreTB O5Angular Fixed52End".split()
HEAVY = {f"BFSSFixed52TrialSums{n:02d}" for n in range(5, 22)}                             # donors with 6 to 11.4 GB: compiled alone
R = "research/"
DIRS = [R + d for d in ("zero-modes-20261223/lean", "colour-cell-20261223/lean", "rwe-crosswalk-20261223/lean", "claim-a-20261223/lean", "invariant-spectrum-20261225/lean", "invariant-spectrum-20261225/supplement",
        "partial-waves-20261226/lean", "partial-waves-20261226/supplement", "rotation-sectors-20261226/lean", "rotation-sectors-20261226/supplement", "multiplets-claude-20261228/lean", "multiplets-20261227/lean", "multiplets-claude-20261229/lean", "multiplets-claude-shell-20261229/lean", "multiplets-claude-residual-20261229/lean", "multiplets-claude-sector-20261229/lean", "zero-modes-claude-hardy-20261229/lean", "zero-modes-claude-angular-20261229/lean", "zero-modes-claude-reduced-20261229/lean", "zero-modes-claude-anchor-20261229/lean", "zero-modes-claude-ward-20261230/lean", "zero-modes-claude-triangle-20261230/lean", "zero-modes-claude-mixed-20261230/lean", "zero-modes-claude-directional-20261230/lean", "zero-modes-claude-angular-20261230/lean")]
LOCAL_EXACT = ROOT / R / "computational/python-first-20261124/bfss-physical-implication/local-exact"
BU_SHA = "be88ab591dcae427270ee570f88312e7a6c5bda02ed1d45e3f3439d94efccafc"
flags = [a for a in sys.argv[1:] if a.startswith("--")]
ml, lean, bu, obj = (Path(a).resolve() for a in sys.argv[1:] if not a.startswith("--"))
ole = lambda m: obj / (m.replace(".", "/") + ".olean")


def restore():
    """Same tests as the repository's qualifiers: digest, count, per-file digest, safe relative paths."""
    with open(bu, "rb") as f:
        assert hashlib.file_digest(f, "sha256").hexdigest() == BU_SHA, "archive digest"
    z, names, pre = zipfile.ZipFile(bu), set(), "compiled/.lake/build/lib/lean/"
    h = json.loads(z.read("bu-final-hashes.json"))
    assert len(z.infolist()) == 6183 and len(h) == 6182
    for i in z.infolist():
        q = PurePosixPath(i.filename)
        assert not q.is_absolute() and ".." not in q.parts and not stat.S_ISLNK(i.external_attr >> 16)
        if i.filename == "bu-final-hashes.json":
            continue
        assert i.filename.startswith(pre) and i.filename.endswith(".olean")
        rel = i.filename.removeprefix(pre)
        t = obj / rel
        if not t.exists():
            t.parent.mkdir(parents=True, exist_ok=True); t.write_bytes(z.read(i))
        assert hashlib.sha256(t.read_bytes()).hexdigest() == h[i.filename.removeprefix("compiled/")], rel
        names.add(rel.removesuffix(".olean").replace("/", "."))
    return names


def imports_of(names):
    """Import lists of the archived modules, read with the pinned Lean. The archive is not closed under imports: some of its modules import modules of the checkout."""
    code = """import Lean
open Lean
def main (a : List String) : IO Unit := do
  for m in (← IO.FS.lines a[1]!) do
    let (d, _) ← readModuleData (a[0]! ++ "/" ++ m.replace "." "/" ++ ".olean" : String)
    IO.println s!"{m} {" ".intercalate (d.imports.toList.map (·.module.toString))}"
"""
    with tempfile.TemporaryDirectory() as d:
        (Path(d) / "I.lean").write_text(code); (Path(d) / "names").write_text("\n".join(sorted(names)) + "\n")
        c = subprocess.run([str(lean / "lean"), "--run", d + "/I.lean", str(obj), d + "/names"], capture_output=True, text=True)
    assert c.returncode == 0, c.stderr
    return {l.split()[0]: l.split()[1:] for l in c.stdout.splitlines()}


sys.setrecursionlimit(20000)
archive = imports_of(restore())
loc = {f.stem: f for d in reversed(DIRS) for f in (ROOT / d).glob("*.lean")}
exact = {f.stem: f for f in LOCAL_EXACT.rglob("*.lean")}
seen, order, deps = {}, [], {}          # modules to compile; deps[m] is the set of modules to compile that m needs, also through the archive


sourceless = set()


def has_source(m):
    b = m.split(".")[-1]
    return m in loc or (ROOT / "lean" / (m.replace(".", "/") + ".lean")).exists() or b in exact or "BFSSFixed52" + b in exact


def visit(m):
    if m.split(".")[0] not in ("OAI", "diagnostics") and m not in loc and not m.startswith("BFSSFixed52"):      # Mathlib and Lean; also prose lines that begin with "import"
        return frozenset()
    if m not in deps:
        if m in archive:
            imp = archive[m]
        else:
            b = m.split(".")[-1]
            p = loc.get(m) or ROOT / "lean" / (m.replace(".", "/") + ".lean")
            if not p.exists():
                p = exact.get(b) or exact.get("BFSSFixed52" + b)
            assert p and p.exists(), m
            seen[m] = p
            imp = [x.group(1) for x in map(re.compile(r"\s*(?:public )?import (?:all )?(\S+)").match, p.read_text().splitlines()) if x]
        if m in seen:
            sourceless.update(d for d in imp if d in archive and not has_source(d))
        deps[m] = frozenset().union(*map(visit, imp))
        if m in seen:
            order.append(m)
    return deps[m] if m in archive else frozenset([m])


for m in MINE:
    visit(m)
env = dict(os.environ, PATH=f"{lean}:{os.environ['PATH']}", LEAN_PATH=":".join(map(str, [obj, ml / ".lake/build/lib/lean", *(p / ".lake/build/lib/lean" for p in (ml / ".lake/packages").iterdir())])))
STRICT = ["-DElab.async=false", "-DautoImplicit=false", "-DwarningAsError=true"]
LOG = obj / "angular_replay_log.json"
sha = {m: hashlib.sha256(seen[m].read_bytes()).hexdigest() for m in order}
log = json.loads(LOG.read_text()) if "--reuse" in flags and LOG.exists() else {"files": {}, "checked": {}, "controls": {}}
kept = []
for m in order:           # a candidate is kept only if it and all candidates it needs have the recorded digest
    if m in MINE and ole(m).exists() and log["files"].get(m, {}).get("sha256") == sha[m] and all(d not in MINE or d in kept for d in deps[m] - {m}):
        kept.append(m)
t0, limit = time.time(), next((60 * float(a.split("=")[1]) for a in flags if a.startswith("--minutes=")), 1e9)


def save():
    (obj / "angular_replay_log.tmp").write_text(json.dumps(log)); os.replace(obj / "angular_replay_log.tmp", LOG)


def pause():
    if time.time() - t0 > limit:
        save(); print("PAUSED", flush=True); os._exit(3)


done, fail, busy, out, cv = {m for m in order if m not in MINE and ole(m).exists()} | set(kept), set(), set(), {}, threading.Condition()
reused = len(done) - len(kept)


def work():
    while True:
        with cv:
            while True:
                left = [m for m in order if m not in done | fail | busy]
                if not left or time.time() - t0 > limit:
                    return
                bad = [m for m in left if any(d in fail for d in deps[m])]
                if bad:
                    fail.update(bad); continue
                ready = [] if busy & HEAVY else [m for m in left if deps[m] <= done and (m not in HEAVY or not busy)]
                if ready:
                    m = ready[0]; busy.add(m); break
                cv.wait()
        ole(m).parent.mkdir(parents=True, exist_ok=True)
        rel = m.replace(".", "/") + ".lean"
        cmd = [lean / "lean", *(["-R", str(seen[m])[:-len(rel) - 1]] if str(seen[m]).endswith("/" + rel) else []), *(STRICT if m in MINE else STRICT[:2]), "-o", str(ole(m)) + ".tmp", seen[m]]
        t, c = time.time(), subprocess.run(list(map(str, cmd)), env=env, capture_output=True, text=True, timeout=3000)
        with cv:
            busy.discard(m); out[m] = c.stdout + c.stderr
            if c.returncode == 0:
                os.rename(str(ole(m)) + ".tmp", ole(m)); done.add(m)
                if m in MINE:
                    log["files"][m] = {"sha256": sha[m], "seconds": round(time.time() - t), "output": out[m]}; save()
            else:
                fail.add(m); print(m, "FAIL\n", out[m][:3000])
            if m in MINE or len(done) % 25 == 0:
                print(f"{len(done)}/{len(order)} {m} {time.time() - t:.0f}s", flush=True)
            cv.notify_all()


def controls():
    """(file, text, altered text): the compiled proof must not prove the altered statement."""
    return [("GenAct", "Matrix Idx Idx ℂ := (1 / 4 : ℂ) • Ms i j", "Matrix Idx Idx ℂ := (1 / 2 : ℂ) • Ms i j"),                          # normalization of the row generators
            ("FormSym", "rp a (BB T x v b) = -rp (BB T x v a) b", "rp a (BB T x v b) = rp (BB T x v a) b"),                                # skewness of the correction operator
            ("PointForm", "([iD X 7 0, iD X 1 1, iD X 1 2, iZ X 7 0 1, iZ X 7 0 2,", "([iD X 6 0, iD X 1 1, iD X 1 2, iZ X 7 0 1, iZ X 7 0 2,"),   # multiplicity of a zero row
            ("PointForm", "mL (X c) (LS d c) ++ mL (-4 * X d) (LJ c d)", "mL (X c) (LS d c) ++ mL (4 * X d) (LJ c d)"),                    # sign in a mixed direction
            ("PhiDer", "(80 * X j * opT (zL X) k (seedV k) i +", "(40 * X j * opT (zL X) k (seedV k) i +"),                                # derivative of Φ
            ("TwoDot", "[(1, cX h k L κ A), (1, cY (1 - h) k L κ' A')]", "[(1, cX h k L κ A), (0, cY (1 - h) k L κ' A')]"),                # without the contribution from above
            ("SecTB", "((a, b - 1, 0), 1, -2 * b)]", "((a, b - 1, 0), 1, 2 * b)]"),                                                        # gradient of u
            ("O5Angular", "= 1 * rowsScal (tauRows l r) x", "= 2 * rowsScal (tauRows l r) x"),
            ("O5Angular", "= 2 * 1 * rowsScal (betaRows l r) x", "= 1 * 1 * rowsScal (betaRows l r) x"),
            ("Fixed52End", "fixed52_conditional_nonzero_kernel 1\n", "fixed52_conditional_nonzero_kernel 2\n")]


def chains():
    """(file, text, altered text, files): the altered file and all but the last of `files` compile; the last must be rejected."""
    T = DATA
    return [("AngTables", *T[0], ["Ang123C0"]), ("AngTables", *T[1], ["SecTB", "SecEnd", "SecAg01"]), ("AngTables", *T[2], ["SecTB", "SecEnd", "SecAg01"])]


DATA = [("39710418236419866624/", "39710418236419866625/"),                       # one coefficient of β, against the evaluation at (1, 2, 3)
        ("((0, 0, 0), 720)]", "((0, 0, 0), 721)]"), ("-1280/3)]", "-1281/3)]")]
for t in controls() + chains():
    assert seen[t[0]].read_text().count(t[1]) == 1, t[:2]


def all_axioms():
    """All axioms on which any constant of any candidate module depends, read from the compiled files (own traversal)."""
    code = """import Lean
open Lean
def main (a : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules (a.toArray.map fun m => {module := m.toName}) {}
  let mut st : Array Name := #[]
  for m in a do
    let some i := env.getModuleIdx? m.toName | throw (IO.userError m)
    st := st ++ env.header.moduleData[i]!.constNames
  let own := st.size
  let mut seen : Std.HashSet Name := {}
  let mut ax : List String := []
  while h : st.size > 0 do
    let c := st[st.size - 1]
    st := st.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some i := env.find? c | throw (IO.userError s!"missing {c}")
    if i matches .axiomInfo _ then ax := toString c :: ax
    for d in i.getUsedConstantsAsSet do
      if !seen.contains d then st := st.push d
  IO.println s!"{own} {seen.size} {" ".intercalate ax}"
"""
    with tempfile.TemporaryDirectory() as d:
        (Path(d) / "A.lean").write_text(code)
        c = subprocess.run([str(lean / "lean"), "--run", d + "/A.lean", *MINE], env=env, capture_output=True, text=True)
    assert c.returncode == 0, c.stdout + c.stderr
    own, n, *ax = c.stdout.split()
    assert set(ax) <= {"propext", "Classical.choice", "Quot.sound"}, ax
    return {"candidate_constants": int(own), "constants_visited": int(n), "axioms": sorted(ax)}


T = [threading.Thread(target=work) for _ in range(2)]
[t.start() for t in T]; [t.join() for t in T]
assert not fail, fail
pause()
out.update((m, log["files"][m]["output"]) for m in MINE)
std, axioms = {"propext", "Classical.choice", "Quot.sound"}, {}
for m in MINE:
    for name, ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out.get(m, "")):
        axioms[name] = sorted(a.strip() for a in ax.split(","))
        assert set(axioms[name]) <= std, name
    assert not re.search(r"\b(sorry|admit|native_decide|implemented_by|extern|unsafe)\b|^\s*axiom\b", seen[m].read_text(), re.M), m
rep = {"status": "LOCAL_PASS_NOT_QUALIFIED", "lean": subprocess.run([lean / "lean", "--version"], capture_output=True, text=True).stdout.strip(),
       "mathlib": subprocess.run(["git", "rev-parse", "HEAD"], cwd=ml, capture_output=True, text=True).stdout.strip(),
       "archive": {"artifact": 17327040900, "run": 50520343201, "sha256": BU_SHA, "modules": len(archive), "imported_directly_without_source": sorted(sourceless)},
       "donors_from_checkout": len(order) - len(MINE), "donors_reused_from_OBJ": reused, "donor_sources_sha256": hashlib.sha256("".join(f"{hashlib.sha256(seen[m].read_bytes()).hexdigest()}  {m}\n" for m in sorted(order) if m not in MINE).encode()).hexdigest(), "sources_sha256": {m: hashlib.sha256(seen[m].read_bytes()).hexdigest() for m in MINE}, "seconds": {m: log["files"][m]["seconds"] for m in MINE}, "candidates_from_earlier_segments_of_this_replay": len(kept), "axioms": axioms, "axioms_all_constants": all_axioms()}
if "--check" in flags:
    rep["leanchecker"] = {}
    def check(m):
        if log["checked"].get(m) != sha[m] and time.time() - t0 < limit:
            t, c = time.time(), subprocess.run([str(lean / "leanchecker"), "-v", m], env=env, capture_output=True, text=True)
            assert c.returncode == 0, m + c.stdout + c.stderr
            with cv:
                log["checked"][m] = sha[m]; save(); print(f"checked {m} {time.time() - t:.0f}s", flush=True)
    list(ThreadPoolExecutor(2).map(check, MINE)); pause()
    rep["leanchecker"] = {m: 0 for m in MINE if log["checked"][m] == sha[m]}
if "--controls" in flags:
    rep["controls_rejected"] = []
    def altered(t):
        m, a, b = t
        src = seen[m].read_text()
        assert src.count(a) == 1, (m, a)
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / (m + ".lean"); f.write_text(src.replace(a, b))
            return subprocess.run([str(lean / "lean"), *STRICT, str(f)], env=env, capture_output=True, text=True, timeout=3000)
    for m, a, b in controls():
        key = sha[m] + a + b
        if key in log["controls"]:
            rep["controls_rejected"].append(log["controls"][key]); continue
        pause(); c = altered((m, a, b))
        err = re.findall(r"error: (.*)", c.stdout + c.stderr)
        assert c.returncode != 0 and err and not any("timeout" in e for e in err), (m, b, err)      # a timeout is not a rejection
        rep["controls_rejected"].append({"file": m, "altered": b, "errors": [e[:120] for e in err[:3]]}); log["controls"][key] = rep["controls_rejected"][-1]; save(); print("rejected", m, b, flush=True)
    rep["data_controls_rejected"] = []
    for m, a, b, files in chains():
        src, key = seen[m].read_text(), sha[m] + a + b
        if key in log["controls"]:
            rep["data_controls_rejected"].append(log["controls"][key]); continue
        pause()
        assert src.count(a) == 1 and a != b, (m, a)
        with tempfile.TemporaryDirectory() as d:
            e2 = dict(env, LEAN_PATH=d + ":" + env["LEAN_PATH"])
            for n, text in [(m, src.replace(a, b))] + [(n, seen[n].read_text()) for n in files]:
                f = Path(d) / (n + ".lean"); f.write_text(text)
                c = subprocess.run([str(lean / "lean"), "-R", d, *STRICT, "-o", str(Path(d) / (n + ".olean")), str(f)], env=e2, capture_output=True, text=True, timeout=3000)
                err = re.findall(r"error: (.*)", c.stdout + c.stderr)
                assert (c.returncode != 0) == (n == files[-1]) and not any("timeout" in e for e in err), (n, err)
        rep["data_controls_rejected"].append({"original": a.strip(), "altered": b.strip(), "rejected_by": files[-1], "errors": [e[:120] for e in err[:3]]}); log["controls"][key] = rep["data_controls_rejected"][-1]; save(); print("rejected", b, flush=True)
print(json.dumps(rep, indent=1, ensure_ascii=False))
