#!/usr/bin/env python3
"""Source-first replay of `FCP.Fixed52End.fixed52_nonzero_kernel`. No archived or cached project object is read.

    python3 -I tools/source_replay.py MATHLIB LEAN_BIN OUT [options]

MATHLIB       checkout of mathlib4 at the revision of lean/lake-manifest.json after `lake exe cache get` (trusted base, with the packages it pins)
LEAN_BIN      bin directory of the toolchain of lean/lean-toolchain (trusted base)
OUT           work directory: src/ (sources), obj/ (objects made here), log.jsonl (checkpoints), receipt.json. About 16 GB
--budget=MB   memory for the running jobs together (default 12000); --workers=N (default 2)
--minutes=N   start nothing new after N minutes, exit code 3; call again with the same OUT to continue
--phase=P     build, check, scan or all (default). `check`: stock leanchecker on every project module, not only on new ones
--only=REGEX  with --phase=build: the matching modules and what they import; with --phase=check: the matching modules. For several machines. To join two work
              directories, copy obj/ of one over the other and append its log.jsonl; the next start verifies every key and every object digest again
--unpack      take the generated sources from data/generated_sources.tar.xz instead of running the generators (no node needed)
--learn       a module of policy S that fails is compiled again without warningAsError and logged as W (used once to write the policy column)

1. `recover_sources.py` regenerates the uncommitted modules. Every source file must have the SHA-256 of data/closure.tsv.
2. The imports are read from the sources. They must be closed: each import is in the table or in MATHLIB or in the toolchain, and nothing in MATHLIB has the name of a table module.
3. Each module is compiled from OUT/src into OUT/obj, with `-DElab.async=false -DautoImplicit=false -DwarningAsError=true`, or without the last option where the table says W.
4. A checkpoint is keyed by source, toolchain, Mathlib revision and the keys of all imports; an object made without warningAsError counts only for policy W. On a restart an object is kept only if its key and its own SHA-256 agree.
5. The object digests are compared with data/closure.tsv (archived BU objects) and data/measured.tsv, for information. A difference is reported, it is not an error.
Memory: a job starts only if its expected memory (data/measured.tsv) fits the budget. If the sum exceeds the budget, the youngest job is stopped and later run alone."""
import collections, hashlib, json, os, re, shutil, subprocess, sys, threading, time
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]; ROOT = HERE.parents[1]; DATA = HERE / "data"
pos = [a for a in sys.argv[1:] if not a.startswith("--")]
opt = dict((a[2:].split("=", 1) + ["1"])[:2] for a in sys.argv[1:] if a.startswith("--"))
assert len(pos) == 3 and set(opt) <= {"budget", "workers", "minutes", "phase", "only", "learn", "unpack"}, __doc__
ML, LEAN, OUT = (Path(p).resolve() for p in pos)
BUDGET, WORKERS, LIMIT = int(opt.get("budget", 12000)), int(opt.get("workers", 2)), 60 * float(opt.get("minutes", 1e9))
PHASE, ONLY, T0 = opt.get("phase", "all"), re.compile(opt.get("only", "")), time.time()
SRC, OBJ, LOG = OUT / "src", OUT / "obj", OUT / "log.jsonl"
ROOT_MODULE, ROOT_CONSTANT, STANDARD = "Fixed52End", "FCP.Fixed52End.fixed52_nonzero_kernel", {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|implemented_by|extern|unsafe)\b|^\s*axiom\b", re.M)
rel = lambda m: m.replace(".", "/")
sha = lambda b: hashlib.sha256(b).hexdigest()


def file_sha(p):
    with open(p, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def table(name):
    f = DATA / name
    if not f.exists():
        return {}
    head, *rows = [l.split("\t") for l in f.read_text().splitlines()]
    return {r[0]: dict(zip(head[1:], r[1:])) for r in rows}


def strip(s):
    """The source without comments and strings, for the token filter."""
    s, out, i, depth = s, [], 0, 0
    for t in re.finditer(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"|[^/\-"]+|.', s, re.S):
        t = t.group()
        if t == "/-": depth += 1
        elif t == "-/" and depth: depth -= 1
        elif not depth and not t.startswith("--") and not t.startswith('"'): out.append(t)
    return "".join(out)


# --- the trusted base ---
version = subprocess.run([LEAN / "lean", "--version"], capture_output=True, text=True).stdout.strip()
toolchain = (ROOT / "lean/lean-toolchain").read_text().strip().split(":v")[1]
assert f"version {toolchain}," in version, version
pins = {p["name"]: p["rev"] for p in json.loads((ROOT / "lean/lake-manifest.json").read_text())["packages"]}
rev = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ML, capture_output=True, text=True).stdout.strip()
assert rev == pins["mathlib"], rev
BASE = [ML / ".lake/build/lib/lean", *sorted(p / ".lake/build/lib/lean" for p in (ML / ".lake/packages").iterdir()), LEAN.parent / "lib/lean"]
ENV = dict(os.environ, PATH=f"{LEAN}:{os.environ['PATH']}", LEAN_PATH=":".join(map(str, [OBJ, *BASE[:-1]])))

# --- sources ---
T, M = table("closure.tsv"), table("measured.tsv")
for m in T:
    assert not any((b / (rel(m) + ".olean")).exists() for b in BASE), m
assert all(m.split(".")[0] not in ("Mathlib", "Lean", "Init", "Std", "Batteries") for m in T)
OBJ.mkdir(parents=True, exist_ok=True)
gen = OUT / "generated"
if any(r["origin"] == "generated" for r in T.values()) and not (gen / "manifest.json").exists():
    shutil.rmtree(gen, ignore_errors=True)
    subprocess.run([sys.executable, "-I", str(HERE / "tools/recover_sources.py"), str(gen), *(["--unpack"] if "unpack" in opt else [])], check=True, stdout=subprocess.DEVNULL)
deps, text_sha = {}, {}
for m, r in T.items():
    data = (gen / "src" / (rel(m) + ".lean") if r["origin"] == "generated" else ROOT / r["path"]).read_bytes()
    assert sha(data) == r["source_sha256"], m
    f = SRC / (rel(m) + ".lean")
    if not f.exists() or f.read_bytes() != data:
        f.parent.mkdir(parents=True, exist_ok=True); f.write_bytes(data)
    text = data.decode()
    assert not FORBIDDEN.search(strip(text)), m
    imp = []                                                         # the header: imports come before everything else except comments
    for t in re.finditer(r"/-(?:[^-/]|-(?!/)|/(?!-))*-/|--[^\n]*|\s+|import\s+(\S+)|(?s:.)", text):
        if t.group(1): imp.append(t.group(1))
        elif not (t.group().isspace() or t.group().startswith(("/-", "--"))): break
    base = [i for i in imp if i not in T]
    assert all(any((b / (rel(i) + ".olean")).exists() for b in BASE) for i in base), (m, base)
    deps[m] = [i for i in imp if i in T]
order, state = [], {}


def visit(m):
    stack = [(m, iter(deps[m]))]
    state[m] = 1
    while stack:
        x, it = stack[-1]
        d = next(it, None)
        if d is None:
            stack.pop(); state[x] = 2; order.append(x)
        elif d not in state:
            state[d] = 1; stack.append((d, iter(deps[d])))
        else:
            assert state[d] == 2, ("cycle", x, d)


visit(ROOT_MODULE)
assert len(order) == len(T), ("not needed", sorted(set(T) - set(order))[:5])
KEY = {}
for m in order:
    KEY[m] = sha("\n".join([m, T[m]["source_sha256"], version, rev, *(KEY[d] for d in deps[m])]).encode())

# --- checkpoints ---
log, cv = {"build": {}, "check": {}}, threading.Condition()
for l in LOG.read_text().splitlines() if LOG.exists() else []:
    e = json.loads(l) if l.endswith("}") else {}
    if e: log[e["phase"]][e["module"]] = e


def note(e):
    log[e["phase"]][e["module"]] = e
    with open(LOG, "a") as f:
        f.write(json.dumps(e) + "\n")


ole = lambda m: OBJ / (rel(m) + ".olean")
good = set()
for m in order:
    e = log["build"].get(m)
    if e and e["key"] == KEY[m] and (e["policy"] == "S" or T[m]["policy"] == "W" or "learn" in opt) and ole(m).exists() and file_sha(ole(m)) == e["object"] and all(d in good for d in deps[m]):
        good.add(m)
for f in OBJ.rglob("*"):                                             # nothing foreign may stay in the search path
    if f.is_file() and f.relative_to(OBJ).with_suffix("").as_posix().replace("/", ".") not in good:
        f.unlink()
print(f"{len(T)} modules, {sum(r['origin'] == 'generated' for r in T.values())} generated, {len(good)} built, {len(log['check'])} checked before", flush=True)


def anon(pid):
    try:
        return int(re.search(r"RssAnon:\s+(\d+)", Path(f"/proc/{pid}/status").read_text())[1]) // 1024
    except (OSError, TypeError):
        return 0


def tree(pid):
    s = anon(pid)
    try:
        for c in Path(f"/proc/{pid}/task/{pid}/children").read_text().split():
            s += tree(int(c))
    except OSError:
        pass
    return s


def run_all(phase, todo, ready, command, finish):
    """Runs the jobs of `todo` in order, `ready(m)` permitting, within workers, budget and time."""
    todo, need, running, failed = list(todo), {}, {}, []
    col = {"build": "build_mb", "check": "check_mb"}[phase]
    expect = lambda m: need.get(m) or max(700, int(1.05 * int(M.get(m, {}).get(col) or 0))) if m in M or m in need else (1300 if T[m]["origin"] == "generated" else 3000)
    while todo or running:
        if not failed and time.time() - T0 < LIMIT:
            free = BUDGET - sum(max(j["est"], j["now"]) for j in running.values())
            for m in [m for m in todo[:4000] if ready(m)][:50]:
                if len(running) >= WORKERS: break
                if running and expect(m) > free: continue
                f = open(OUT / f"{phase}-{len(running)}-{m}.out", "w+b")
                p = subprocess.Popen(list(map(str, command(m))), env=ENV, stdout=f, stderr=subprocess.STDOUT)
                running[m] = dict(p=p, f=f, t=time.time(), est=expect(m), now=0, mb=0); free -= expect(m); todo.remove(m)
        elif not running:
            break
        time.sleep(0.05)
        for m, j in running.items():
            j["now"] = tree(j["p"].pid); j["mb"] = max(j["mb"], j["now"])
        if len(running) > 1 and sum(j["now"] for j in running.values()) > BUDGET:
            m = max(running, key=lambda m: running[m]["t"]); j = running.pop(m)
            j["p"].kill(); j["p"].wait(); j["f"].close(); os.unlink(j["f"].name)
            need[m] = BUDGET; todo.insert(0, m); print("memory: later alone:", m, flush=True)
        for m in [m for m, j in running.items() if j["p"].poll() is not None]:
            j = running.pop(m); j["f"].seek(0); text = j["f"].read().decode(errors="replace"); j["f"].close(); os.unlink(j["f"].name)
            res = finish(m, j["p"].returncode, text, round(time.time() - j["t"], 1), j["mb"])
            if res is False: failed.append(m)
            if res == "again": todo.insert(0, m)
    if failed:
        sys.exit(f"FAILED {failed}")
    if todo:
        print("PAUSED", phase, len(todo), "left", flush=True); sys.exit(3)


loose = {m for m in T if T[m]["policy"] == "W"}


def build_done(m, code, text, sec, mb):
    if code and "learn" in opt and m not in loose:
        loose.add(m); print("W", m, text[:300].replace("\n", " "), flush=True); return "again"
    if code != 0 or "error:" in text or "declaration uses" in text:
        print("FAIL", m, code, text[:2000], flush=True); return False
    ax = {a.strip() for x in re.findall(r"depends on axioms: \[([^\]]*)\]", text) for a in x.split(",")}
    assert ax <= STANDARD, (m, ax)
    os.replace(str(ole(m)) + ".tmp", ole(m)); good.add(m)
    note(dict(phase="build", module=m, key=KEY[m], object=file_sha(ole(m)), seconds=sec, mb=mb, policy="W" if m in loose else "S", warnings=text.count("warning:")))
    if len(good) % 100 == 0 or sec > 60: print(f"{len(good)}/{len(T)} {m} {sec}s {mb}MB {time.time() - T0:.0f}s", flush=True)


def build_cmd(m):
    ole(m).parent.mkdir(parents=True, exist_ok=True)
    return [LEAN / "lean", "-R", SRC, "-DElab.async=false", "-DautoImplicit=false", *(["-DwarningAsError=true"] if m not in loose else []), "-o", str(ole(m)) + ".tmp", SRC / (rel(m) + ".lean")]


def check_done(m, code, text, sec, mb):
    if code != 0 or f"replaying {m}" not in text:
        print("FAIL check", m, code, text[:2000], flush=True); return False
    note(dict(phase="check", module=m, key=KEY[m], object=log["build"][m]["object"], seconds=sec, mb=mb))
    k = len(log["check"])
    if k % 200 == 0 or sec > 120: print(f"checked {k} {m} {sec}s {mb}MB {time.time() - T0:.0f}s", flush=True)


checked = lambda m: log["check"].get(m, {}).get("key") == KEY[m] and log["check"][m]["object"] == log["build"][m]["object"]
if PHASE in ("build", "all"):
    want = {m for m in order if ONLY.search(m)}
    for m in reversed(order):
        if m in want: want.update(deps[m])
    run_all("build", [m for m in order if m in want and m not in good], lambda m: all(d in good for d in deps[m]), build_cmd, build_done)
if PHASE in ("check", "all"):
    assert all(m in good for m in order if ONLY.search(m)), "build first"
    run_all("check", [m for m in order if ONLY.search(m) and not checked(m)], lambda m: True, lambda m: [LEAN / "leanchecker", "-v", m], check_done)
if PHASE in ("scan", "all"):
    assert len(good) == len(T), "build first"
    c = subprocess.run([str(LEAN / "lean"), "--run", str(HERE / "tools/closure.lean"), ROOT_MODULE, ROOT_CONSTANT], env=ENV, capture_output=True, text=True)
    assert c.returncode == 0, c.stderr
    *rows, last = [l.split("\t") for l in c.stdout.splitlines()]
    assert last[0] == "AXIOMS" and set(last[2].split()) <= STANDARD, last
    st = OUT / "statement.lean"
    st.write_text(f"import {ROOT_MODULE}\nset_option pp.fullNames true\n#check @{ROOT_CONSTANT}\n#print axioms {ROOT_CONSTANT}\n")
    s = subprocess.run([str(LEAN / "lean"), str(st)], env=ENV, capture_output=True, text=True)
    assert s.returncode == 0, s.stdout
    names = [r[0] for r in rows]
    assert set(T) <= set(names)
    base = [n for n in names if n not in T]
    find = lambda n: next(b / (rel(n) + ".olean") for b in BASE if (b / (rel(n) + ".olean")).exists())
    (OUT / "closure_rows.tsv").write_text(c.stdout)
    B, C = log["build"], log["check"]
    done = [m for m in order if checked(m)]
    same = lambda col, tab: [m for m in order if tab.get(m, {}).get(col, "-") not in ("-", "")]
    arch = same("archived_object_sha256", T); prev = same("object_sha256", M)
    rep = {"status": "LOCAL_SOURCE_FIRST_NOT_QUALIFIED" if len(done) == len(T) else "INCOMPLETE_CHECK", "lean": version, "mathlib": rev, "root": ROOT_CONSTANT, "statement_and_axioms": s.stdout,
           "constants_reached": int(last[1]), "axioms_reached": sorted(last[2].split()),
           "modules": {"project": len(T), "generated": sum(r["origin"] == "generated" for r in T.values()), "committed": sum(r["origin"] == "committed" for r in T.values()), "base": len(base),
                       "project_with_a_reached_constant": sum(int(r[2]) > 0 for r in rows if r[0] in T)},
           "compiled_without_warningAsError": [m for m in order if T[m]["policy"] == "W"], "leanchecker_exit_0": len(done),
           "source_list_sha256": sha("".join(f"{T[m]['source_sha256']}  {m}\n" for m in sorted(T)).encode()), "object_list_sha256": sha("".join(f"{B[m]['object']}  {m}\n" for m in sorted(T)).encode()),
           "base_object_list_sha256": sha("".join(f"{file_sha(find(n))}  {n}\n" for n in sorted(base)).encode()),
           "archived_objects_compared": len(arch), "archived_objects_different": [m for m in arch if B[m]["object"] != T[m]["archived_object_sha256"]],
           "earlier_objects_compared": len(prev), "earlier_objects_different": [m for m in prev if B[m]["object"] != M[m]["object_sha256"]],
           "build_hours": round(sum(B[m]["seconds"] for m in T) / 3600, 2), "build_peak_mb": max(B[m]["mb"] for m in T), "check_hours": round(sum(C[m]["seconds"] for m in done) / 3600, 2), "check_peak_mb": max([C[m]["mb"] for m in done] or [0])}
    (OUT / "receipt.json").write_text(json.dumps(rep, indent=1, ensure_ascii=False) + "\n")
    print(json.dumps(rep, indent=1, ensure_ascii=False)[:6000])
