"""Local strict compile of the candidate files of this directory. Not a qualifier; it changes nothing in the repository.

    python3 replay_local.py MATHLIB LEAN_BIN BU_ZIP OBJ [--check] [--controls]

MATHLIB     checkout of leanprover-community/mathlib4 at the revision of lean/lake-manifest.json, after `lake exe cache get`
LEAN_BIN    bin directory of the toolchain of lean/lean-toolchain
BU_ZIP      artifact 17327040900 of run 50520343201 (the archived BU build), read only. Its digest and all 6182 file digests are checked
OBJ         output directory, one root for the archive and for the new .olean files (reused if present; use an empty one for a clean replay)
--check     also run the stock leanchecker on the candidate files
--controls  also compile the altered statements of `controls()`; each must be rejected

Everything the archive does not contain is compiled from this checkout. Modules that have no source in the checkout come only from the archive; the receipt lists those that
a compiled module imports directly. Other `diagnostics.X` have their source in LOCAL_EXACT as X.lean or BFSSFixed52X.lean.
Donors are compiled without warningAsError, the candidate files with it. Two workers.
"""
import hashlib, json, os, re, stat, subprocess, sys, tempfile, threading, time, zipfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path, PurePosixPath

ROOT, HERE = Path(__file__).resolve().parents[3], Path(__file__).resolve().parents[1]
MINE = ["PackedColumns", "TriangleGauge", "TensorTree", "TreeRecords", "TriangleData", "SeedTensor", "SeedCompare", "PointPowers", "InvariantPowers", "PointsSix", "SeedMoments",
        "SixthMoment", "PointsHighA", "PointsHighB", "PointsHighC", "HigherMoments", "PureRecords", "SectionParity", "BetaParity", "ParityRecords"]
R = "research/"
DIRS = [R + d for d in ("zero-modes-20261223/lean", "colour-cell-20261223/lean", "rwe-crosswalk-20261223/lean", "claim-a-20261223/lean", "invariant-spectrum-20261225/lean", "invariant-spectrum-20261225/supplement",
        "partial-waves-20261226/lean", "partial-waves-20261226/supplement", "rotation-sectors-20261226/lean", "rotation-sectors-20261226/supplement", "multiplets-claude-20261228/lean", "multiplets-20261227/lean", "multiplets-claude-20261229/lean", "multiplets-claude-shell-20261229/lean", "multiplets-claude-residual-20261229/lean", "multiplets-claude-sector-20261229/lean", "zero-modes-claude-hardy-20261229/lean", "zero-modes-claude-angular-20261229/lean", "zero-modes-claude-reduced-20261229/lean", "zero-modes-claude-anchor-20261229/lean", "zero-modes-claude-ward-20261230/lean", "zero-modes-claude-triangle-20261230/lean")]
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
done, fail, busy, out, cv = {m for m in order if m not in MINE and ole(m).exists()}, set(), set(), {}, threading.Condition()
reused = len(done)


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
                ready = [m for m in left if deps[m] <= done]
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
            else:
                fail.add(m); print(m, "FAIL\n", out[m][:3000])
            if m in MINE or len(done) % 25 == 0:
                print(f"{len(done)}/{len(order)} {m} {time.time() - t:.0f}s", flush=True)
            cv.notify_all()


def controls():
    """(file, text, altered text): the compiled proof must not prove the altered statement."""
    return [("PackedColumns", "  Complex.I • packedContraction (univ", "  packedContraction (univ"),
            ("TriangleGauge", "else if b3 t x = 1 then -1 else 1", "else if b3 t x = 1 then 1 else -1"),
            ("TriangleGauge", "pos k < pos i then 1 else 0", "pos k < pos i then 0 else 0"),
            ("TriangleGauge", "ZMod 4 := ![![0, 0, 0, 3, 1, 2, 0, 0]", "ZMod 4 := ![![0, 0, 0, 1, 3, 2, 0, 0]"),
            ("TensorTree", "  | false, p => Int.neg p", "  | false, p => p"),
            ("TreeRecords", "(bif Qp m rows then 2 else 0)) (Int.mul g v)", "(bif Qp m rows then 0 else 0)) (Int.mul g v)"),
            ("PointPowers", "‖(fieldK fun x => (X x : ℝ))^[p] s₀‖ ^ 2 = 4 ^ p *", "‖(fieldK fun x => (X x : ℝ))^[p] s₀‖ ^ 2 = 2 ^ p *"),
            ("InvariantPowers", "a * b * c + 2 * d * e * f", "a * b * c - 2 * d * e * f"),
            ("SeedCompare", "ipT secT = 8072064", "ipT secT = 8072063"),
            ("PointsSix", "= 1362267916800 ∧", "= 1362267916801 ∧"),
            ("SixthMoment", "+ 24868000 / 91 * detG x := by", "+ 24868001 / 91 * detG x := by"),
            ("HigherMoments", "-649086566400 / 13)", "649086566400 / 13)"),
            ("HigherMoments", "theorem idx5 : idx 5 = {(5, 0, 0)", "theorem idx5 : idx 5 = {(5, 0, 1)"),
            ("PureRecords", "eqv (prodL 1 l r) (frzL (look FCP.BFSSFixed52TrialRows.rec_y true l r))) = true", "eqv (prodL 1 l r) (frzL (look FCP.BFSSFixed52TrialRows.rec_mass true l r))) = true"),
            ("PureRecords", "l r x = 1 * FCP.BFSSFixed52MassBridge.massPoly l r x", "l r x = 2 * FCP.BFSSFixed52MassBridge.massPoly l r x"),
            ("SectionParity", "∃ y, Reach x y ∧ ∀ j : Fin 9, 3 ≤ j.val", "∃ y, Reach x y ∧ ∀ j : Fin 9, 2 ≤ j.val"),
            ("SectionParity", "theorem tau_parity {l r : ℕ × ℕ} (h : ¬ Even", "theorem tau_parity {l r : ℕ × ℕ} (h : Even"),
            ("BetaParity", "U (Ty T s (R x) w) = ∑ r, O r s •", "U (Ty T s (R x) w) = ∑ r, O s r •"),
            ("ParityRecords", "(l.2 + r.2) % 2 = 1", "(l.2 + r.2) % 2 = 0")]


def chains():
    """(file, text, altered text, files): the altered data file and all but the last of `files` compile; the last must be rejected."""
    f = seen["TriangleData"].read_text()
    rows = [l for l in f.splitlines() if l.startswith("  ⟨")]
    s = rows[1]; j = re.search(r"\[(\d), (\d), (\d), (\d)\]", s)
    t = next(l for l in rows if re.search(r", 1\d, \[", l) and len(re.search(r"\[(.*?)\]", l).group(1).split(", ")) == 8)      # a sector with eight active triangles
    k = re.search(r"\[(.*?)\]", t).group(1).split(", ")
    g = re.search(r"⟨\(\.(negSucc|ofNat) (\d+)\)", s)
    v = -int(g.group(2)) - 1 if g.group(1) == "negSucc" else int(g.group(2))
    w = f"⟨(.ofNat {-v})" if v < 0 else f"⟨(.negSucc {v - 1})"
    return [("TriangleData", s, s.replace(g.group(0), w), ["SeedTensor", "SeedCompare"]),
            ("TriangleData", t, t.replace("[" + ", ".join(k) + "]", "[" + ", ".join([k[1], k[0]] + k[2:]) + "]"), ["SeedTensor", "SeedCompare"])]


T = [threading.Thread(target=work) for _ in range(2)]
[t.start() for t in T]; [t.join() for t in T]
assert not fail, fail
std, axioms = {"propext", "Classical.choice", "Quot.sound"}, {}
for m in MINE:
    for name, ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out[m]):
        axioms[name] = sorted(a.strip() for a in ax.split(","))
        assert set(axioms[name]) <= std, name
    assert not re.search(r"\b(sorry|admit|native_decide|implemented_by|extern|unsafe)\b|^\s*axiom\b", seen[m].read_text(), re.M), m
rep = {"status": "LOCAL_PASS_NOT_QUALIFIED", "lean": subprocess.run([lean / "lean", "--version"], capture_output=True, text=True).stdout.strip(),
       "mathlib": subprocess.run(["git", "rev-parse", "HEAD"], cwd=ml, capture_output=True, text=True).stdout.strip(),
       "archive": {"artifact": 17327040900, "run": 50520343201, "sha256": BU_SHA, "modules": len(archive), "imported_directly_without_source": sorted(sourceless)},
       "donors_from_checkout": len(order) - len(MINE), "donors_reused_from_OBJ": reused, "donor_sources_sha256": hashlib.sha256("".join(f"{hashlib.sha256(seen[m].read_bytes()).hexdigest()}  {m}\n" for m in sorted(order) if m not in MINE).encode()).hexdigest(), "sources_sha256": {m: hashlib.sha256(seen[m].read_bytes()).hexdigest() for m in MINE}, "axioms": axioms}
if "--check" in flags:
    rep["leanchecker"] = {}
    for m, c in zip(MINE, ThreadPoolExecutor(2).map(lambda m: subprocess.run([str(lean / "leanchecker"), "-v", m], env=env, capture_output=True, text=True), MINE)):
        rep["leanchecker"][m] = c.returncode
        assert c.returncode == 0, c.stdout + c.stderr
        print("checked", m, flush=True)
if "--controls" in flags:
    rep["controls_rejected"] = []
    def altered(t):
        m, a, b = t
        src = seen[m].read_text()
        assert src.count(a) == 1, (m, a)
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / (m + ".lean"); f.write_text(src.replace(a, b))
            return subprocess.run([str(lean / "lean"), *STRICT, str(f)], env=env, capture_output=True, text=True, timeout=3000)
    for (m, a, b), c in zip(controls(), ThreadPoolExecutor(2).map(altered, controls())):
        err = re.findall(r"error: (.*)", c.stdout + c.stderr)
        assert c.returncode != 0 and err and not any("timeout" in e for e in err), (m, b, err)      # a timeout is not a rejection
        rep["controls_rejected"].append({"file": m, "altered": b, "errors": [e[:120] for e in err[:3]]}); print("rejected", m, b, flush=True)
    rep["data_controls_rejected"] = []
    for m, a, b, files in chains():
        src = seen[m].read_text()
        assert src.count(a) == 1 and a != b, (m, a)
        with tempfile.TemporaryDirectory() as d:
            e2 = dict(env, LEAN_PATH=d + ":" + env["LEAN_PATH"])
            for n, text in [(m, src.replace(a, b))] + [(n, seen[n].read_text()) for n in files]:
                f = Path(d) / (n + ".lean"); f.write_text(text)
                c = subprocess.run([str(lean / "lean"), "-R", d, *STRICT, "-o", str(Path(d) / (n + ".olean")), str(f)], env=e2, capture_output=True, text=True, timeout=3000)
                err = re.findall(r"error: (.*)", c.stdout + c.stderr)
                assert (c.returncode != 0) == (n == files[-1]) and not any("timeout" in e for e in err), (n, err)
        rep["data_controls_rejected"].append({"original": a.strip(), "altered": b.strip(), "rejected_by": files[-1], "errors": [e[:120] for e in err[:3]]}); print("rejected", b, flush=True)
print(json.dumps(rep, indent=1, ensure_ascii=False))
