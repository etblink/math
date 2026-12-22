"""FIXED52 BY qualifier: native seed characterization (invariant space = seed line), directly consuming AJ/BC/BE.

Modes (each ends with one marker line BFSS_FIXED52_BY_<MODE>_PASS):
  preflight OUT        pins every committed module, the compressed certificate data and the segment generator by Git
                       blob, pins the reused BW qualifier, scans for sorry/admit/native_decide/axiom/implemented_by/
                       extern, checks import discipline, and regenerates the generated modules (byte pins).
  segments OUT K N     shard K of N: regenerates, compiles the five segment dependencies and the segments
                       ExactSeg{j} with j = K mod N, each with -DElab.async=false -DautoImplicit=false
                       -DwarningAsError=true; replays each with stock leanchecker; writes by-shard-K.json with
                       olean SHA-256 of every compiled module. No OAI, no closure: segments import only Mathlib.
  oai OUT              BW's oai mode unchanged (57 OAI source targets; includes LB1C1, W0C2B0N, HBD62, G6Z, G7K,
                       H5E8Y, G4J and every OAI module the chain imports).
  restore OUT          BW's restore mode unchanged (BU run 50520343201 / artifact 17327040900, custody checked), then
                       checks the three closure modules consumed here are present.
  final OUT SEGDIR     verifies the N shard summaries (each of the 309 segments exactly once, PASS), copies the
                       segment oleans after SHA-256 checks, compiles every non-segment module in order against the
                       merged root, requires byte-identical oleans for the five segment dependencies (custody link to
                       the shards), replays every module with stock leanchecker, requires every #print axioms root to
                       use only propext, Classical.choice, Quot.sound, requires the key roots, checks lean/ unchanged.

What GREEN qualifies (FCP.NativeSeedCharacterization): on the original Fock space `Fermion 2`,
  invariantSubspace = Submodule.span ℂ {originalFixed52Seed}, finrank = 1, where invariantSubspace is the common
  kernel of the eight original star-plane generators and colour generators 1, 2; and the group form: fixed by the
  actual gauge action and all plane unitaries (i, 8) iff on the seed line. The seed's invariance and nonvanishing
  are consumed from AJ/BC/BE inside Lean. No physical claim.
"""
import concurrent.futures as cf, gzip, hashlib, json, os, re, shutil, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
L = ROOT / "research/computational/python-first-20261124/bfss-physical-implication/local-exact"
D = L / "native_uniqueness"
LEAN = ROOT / "lean"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = "-DElab.async=false -DautoImplicit=false -DwarningAsError=true"
BW_QUALIFIER_PIN = "490347e76def7ff720565a44223188688db7742e"
NSEG = 309

# Committed modules in compile order; None marks a generated module.
CORE = [
    ("NativeExactChecker", "b29da2f73dddc1b44979f2c96991ffd90cfda179"), ("NativeInZData", "945cfa3f5a8145087ca175b0a8145a72dcf51ed4"), ("NativeCompute", "027e7bd4a2714bf30b53822f184525e0b45f9dc7"), ("NativePhase", "f6a7ec7215b0f887b80a0695c2ca637441aaf110"),
    ("NativeBracket", "3ef6b2542807ec31b0be81d27bddcd105bb3dad0"), ("NativePackedEquations", "49eb182199f9667d99be496abdeaaad1e09d34b1"), ("NativeGenerators", "0a2efeea7afe68c41e48868dcc1f262f945ee86e"),
    ("NativeTermData", "614f98d75773c4d6206668092383dc7291c9b38d"), ("NativeTermLink", "aba0d8d1457afcd4051593e8a2fbac034539fe98"), ("NativeInZSpec", "c9bdf3e410f6240ed74b76074238a9dfce9f1746"), ("NativeSupport", "a116d73ae8775bafd698906683fd13560abbdf48"),
    ("NativeCertData", None), ("NativeHintData", "d9d6d0a59f4a987411be68daf761351a87c87d2f"), ("NativeCompleteDefs", "88de214a168ebf6a3833e1daa1234357884ccfa3"),
] + [("NativeCompleteBuckets0", "2fa6bcaa313438c51d4441d4fe76a979d2eaf3ea"), ("NativeCompleteBuckets1", "74df1a338ea8720ad5dfcea54d9f829c25b78533"), ("NativeCompleteBuckets2", "4a75be35f6865a3331eac866e62e7bd75fe93721"), ("NativeCompleteBuckets3", "f7463fefff78a155f5f8f91d4c5ff8c010ccc17d"), ("NativeCompleteBuckets4", "3e0db51bcaea7d1f01d12e1f92e400b824df9d90"), ("NativeCompleteBuckets5", "b22b4acbd2a0d894680be6728cd6388bca3b4c0a"), ("NativeCompleteBuckets6", "fff3782d942669922b1619ba395c7fa3790b7ea5"), ("NativeCompleteBuckets7", "ee9db787a6434500dfe921f8f3069565deb800e2")] + [
    ("NativeCompleteChk0", "266a6cde0b68563c14eb76304021ce2fd58c66ef"), ("NativeCompleteChk1", "a856156241fbb9e59a760ad80773c668dd135388"), ("NativeCompleteChk2", "bc6cbb3f41ffc5b5dc0c012b27ea9a3d4253ef51"), ("NativeCompleteChk3", "d4140a517984c6984355aaf5360982d41ff37cb2"), ("NativeCompleteChk4", "167d85fe1d8ced0d6b4793a66810527198aca9ce"), ("NativeCompleteChk5", "c1365a23a6bb1629af46e3c077ec8351f5f8b4d6"), ("NativeCompleteChk6", "885dc8e79bf9910ba42cf30234b85de1800574a7"), ("NativeCompleteChk7", "e3593b2a0b7574f94dace44fdbcda33159f760ac")] + [
    ("NativeComplete", "e6969daff3e9a014aa45b0d86ccc8c23f99bef7b"), ("NativeUniqueness", "c7695b2a1f9bccfc868ac2c40a267ce0730fd120"),
]
TAIL = [("ExactLine", None), ("NativeGroupForm", "7970ec64e86b602dc2479cb834c5c9489eb26e31"), ("NativeSeedCharacterization", "e83bd01d4e79c5660a6607a4a6601c7abed0a43b")]
SEG_DEPS = ["NativeExactChecker", "NativeInZData", "NativeCompute", "NativeTermData", "NativeCertData"]
DATA_GZ, DATA_GZ_PIN = D / "certificates/NativeCertData.lean.gz", "a3a0f90ec91faf7ba32f3e4308b3cce2332053f4"
GEN_SCRIPT, GEN_SCRIPT_PIN = D / "gen_exact_segments.py", "a7f3a99d3e2b8229732f66bc1cb36a1e3954d6e4"
GEN_SHA = {"NativeCertData": "82cca020eeda68a76b622342b8590142a5273ab8455b23eeadc27b3e03b0f821",
           "ExactLine": "cf4b4e311e397e399a703a76ff2f2cd2122cca13340fe3f53ffeb4189579f3da",
           "segments": "461371482c6dd2bc786c1a5ff5e3b15e6b93e22f2b9f075cc22a809d5985854f"}
CLOSURE_IMPORTS = {"NativeSeedCharacterization": ["diagnostics.BFSSFixed52GlobalAudit",
                                                  "diagnostics.Fixed52ExchangeChunks.SeedKBinding"],
                   "NativeGroupForm": ["diagnostics.BFSSFixed52ExponentialFixed"]}
NS = "FCP.NativeSeedCharacterization."
KEY_ROOTS = {
    "NativeBracket": ["FCP.NativeBracket.bivectorK_bracket"],
    "NativeUniqueness": [],
    "ExactLine": ["FCP.ExactLine.all_checks"],
    "NativeGroupForm": ["FCP.NativeGroupForm.groupInv_iff_lieInv"],
    "NativeSeedCharacterization": [NS + n for n in ("seed_inv", "inv_iff_mem_span", "invariantSubspace_eq_span",
                                                     "finrank_invariantSubspace", "span_frozenFiber",
                                                     "groupInv_iff_inv", "groupInv_iff_mem_span")],
}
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


def clean(text):
    return re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)


def seg_range(k):
    return (k * 500, 500) if k < 10 else (5000 + (k - 10) * 250, min(250, 79712 - 5000 - (k - 10) * 250))


def generate(out):
    """Regenerate NativeCertData, the 309 segments and ExactLine into OUT/gen; check byte pins and scan."""
    assert blob(DATA_GZ.read_bytes()) == DATA_GZ_PIN, ("data gz", blob(DATA_GZ.read_bytes()))
    assert blob(GEN_SCRIPT.read_bytes()) == GEN_SCRIPT_PIN, ("generator", blob(GEN_SCRIPT.read_bytes()))
    gen = out / "gen"
    if gen.exists():
        shutil.rmtree(gen)
    gen.mkdir(parents=True)
    (gen / "NativeCertData.lean").write_bytes(gzip.decompress(DATA_GZ.read_bytes()))
    r = subprocess.run([sys.executable, "-I", str(GEN_SCRIPT), str(gen)], capture_output=True, text=True)
    assert r.returncode == 0 and r.stdout.strip() == f"{NSEG} segments", r.stdout + r.stderr
    for m in ("NativeCertData", "ExactLine"):
        assert sha((gen / f"{m}.lean").read_bytes()) == GEN_SHA[m], m
    segs = "".join(sha((gen / f"ExactSeg{k}.lean").read_bytes()) for k in range(NSEG))
    assert hashlib.sha256(segs.encode()).hexdigest() == GEN_SHA["segments"]
    assert len(list(gen.glob("*.lean"))) == NSEG + 2
    for f in gen.glob("*.lean"):
        text = f.read_text()
        assert not FORBIDDEN.search(clean(text)), f.name
    for k in range(NSEG):
        a, c = seg_range(k)
        text = (gen / f"ExactSeg{k}.lean").read_text()
        assert re.findall(r"^import (\S+)", text, re.M) == ["NativeCertData", "NativeTermData"]
        assert f"theorem seg : checkRange cert n genRow inZ T r0 {a} {c} = true := by decide +kernel" in text, k
    return gen


def source(m, gen):
    return gen / f"{m}.lean" if m in ("NativeCertData", "ExactLine") or m.startswith("ExactSeg") else D / f"{m}.lean"


def preflight(out):
    names = [m for m, _ in CORE + TAIL]
    local = set(names) | {f"ExactSeg{k}" for k in range(NSEG)}
    for m, pin in CORE + TAIL:
        if pin is None:
            continue
        data = (D / f"{m}.lean").read_bytes()
        assert blob(data) == pin, (m, blob(data))
        text = data.decode()
        assert not FORBIDDEN.search(clean(text)), m
        for imp in re.findall(r"^import (\S+)", text, re.M):
            if imp in local:
                assert imp in names[:names.index(m)] or (imp.startswith("ExactSeg")), (m, imp)
            elif imp.startswith("diagnostics."):
                assert imp in CLOSURE_IMPORTS.get(m, []), (m, imp)
            elif imp.startswith("OAI."):
                assert (LEAN / (imp.replace(".", "/") + ".lean")).is_file(), (m, imp)
            else:
                assert imp.startswith("Mathlib."), (m, imp)
    for m, roots in KEY_ROOTS.items():
        if m in ("ExactLine",):
            continue
        text = (D / f"{m}.lean").read_text()
        for n in roots:
            assert f"#print axioms {n.rsplit('.', 1)[1]}" in text, n
    q = bw()
    oai_sources = set()
    for t in q.OAI_TARGETS:
        assert (LEAN / (t.replace(".", "/") + ".lean")).is_file(), t
    # every OAI import of the chain must lie in the source closure of BW's targets (built by the oai mode)
    stack, seen = list(q.OAI_TARGETS), set()
    while stack:
        mod = stack.pop()
        if mod in seen or not mod.startswith("OAI."):
            continue
        seen.add(mod)
        p = LEAN / (mod.replace(".", "/") + ".lean")
        if p.is_file():
            stack += re.findall(r"^import (\S+)", p.read_text(), re.M)
    oai_sources = seen
    for m, pin in CORE + TAIL:
        if pin is None:
            continue
        for imp in re.findall(r"^import (\S+)", (D / f"{m}.lean").read_text(), re.M):
            if imp.startswith("OAI."):
                assert imp in oai_sources, ("OAI import outside BW's built closure", m, imp)
    generate(out)
    (out / "by-pins.json").write_text(json.dumps({"core": CORE, "tail": TAIL, "data_gz": DATA_GZ_PIN,
        "generator": GEN_SCRIPT_PIN, "generated_sha256": GEN_SHA, "bw_qualifier": BW_QUALIFIER_PIN,
        "closure_imports": CLOSURE_IMPORTS, "key_roots": KEY_ROOTS}, indent=1))
    print("BFSS_FIXED52_BY_PREFLIGHT_PASS")


def lean_env(path):
    return ["lake", "env", "bash", "-c", path]


def roots_of(text):
    text = text.replace("\n", " ")
    roots = {n: [x.strip() for x in a.split(",") if x.strip()]
             for n, a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)}
    roots.update({n: [] for n in re.findall(r"'([^']+)' does not depend on any axioms", text)})
    return roots


def compile_replay(m, gen, obj, logs, root=None):
    """Strict compile and stock leanchecker replay of one module; return its summary."""
    src = source(m, gen)
    pin_root = src.parent
    path = (f"{root}:" if root else "") + f"$LEAN_PATH:{obj}"
    start = time.time()
    cmd = f'LEAN_PATH="{path}" lean -R "{pin_root}" {FLAGS} -o "{obj}/{m}.olean" "{src}"'
    c = subprocess.run(lean_env(cmd), cwd=LEAN, capture_output=True, text=True, timeout=5400)
    (logs / f"{m}.compile.log").write_text(c.stdout + c.stderr)
    assert c.returncode == 0 and (obj / f"{m}.olean").is_file(), (m, (c.stdout + c.stderr)[-3000:])
    secs = round(time.time() - start, 1)
    r = subprocess.run(lean_env(f'LEAN_PATH="{path}" leanchecker -v "{m}"'), cwd=LEAN,
                       capture_output=True, text=True, timeout=5400)
    (logs / f"{m}.replay.log").write_text(r.stdout + r.stderr)
    assert r.returncode == 0 and f"replaying {m}" in r.stdout + r.stderr, (m, (r.stdout + r.stderr)[-3000:])
    roots = roots_of(c.stdout + c.stderr)
    for n, ax in roots.items():
        assert set(ax) <= STANDARD, (m, n, ax)
    for n in KEY_ROOTS.get(m, []):
        assert n in roots, (m, n)
    return {"source_sha256": sha(src.read_bytes()), "olean_sha256": sha((obj / f"{m}.olean").read_bytes()),
            "compile_seconds": secs, "total_seconds": round(time.time() - start, 1), "roots": roots}


def segments(out, k, n):
    gen = generate(out)
    obj, logs = out / "olean", out / "logs"
    obj.mkdir(parents=True, exist_ok=True)
    logs.mkdir(exist_ok=True)
    summary = {"shard": k, "shards": n, "deps": {}, "segments": {}}
    for m in SEG_DEPS:
        summary["deps"][m] = compile_replay(m, gen, obj, logs)
        print(f"MODULE {m} PASS secs={summary['deps'][m]['total_seconds']}", flush=True)
    mine = [j for j in range(NSEG) if j % n == k]
    big = [j for j in mine if j < 10]      # 500-record segments peak near 7.2 GB: one at a time
    small = [j for j in mine if j >= 10]   # 250-record segments peak near 4.6 GB: two at a time
    def one(j):
        s = compile_replay(f"ExactSeg{j}", gen, obj, logs)
        assert set(s["roots"]) == {f"FCP.ExactSeg{j}.seg"}, (j, s["roots"])
        print(f"MODULE ExactSeg{j} PASS secs={s['total_seconds']}", flush=True)
        return j, s
    for j in big:
        summary["segments"][f"ExactSeg{j}"] = one(j)[1]
    with cf.ThreadPoolExecutor(max_workers=int(os.environ.get("BY_WORKERS", "2"))) as ex:
        for j, s in ex.map(one, small):
            summary["segments"][f"ExactSeg{j}"] = s
    assert len(summary["segments"]) == len(mine)
    keep = out / "shard-olean"
    keep.mkdir(exist_ok=True)
    for j in mine:
        shutil.copyfile(obj / f"ExactSeg{j}.olean", keep / f"ExactSeg{j}.olean")
    (out / f"by-shard-{k}.json").write_text(json.dumps(summary, indent=1))
    print(f"BFSS_FIXED52_BY_SEGMENTS_{k}_PASS")
    print("BFSS_FIXED52_BY_SEGMENTS_PASS")


def oai(out):
    bw().oai(out)
    print("BFSS_FIXED52_BY_OAI_PASS")


def restore(out):
    bw().restore(out)
    for mods in CLOSURE_IMPORTS.values():
        for m in mods:
            assert (out / "root" / (m.replace(".", "/") + ".olean")).exists(), m
    print("BFSS_FIXED52_BY_RESTORE_PASS")


def final(out, segdir):
    root = out / "root"
    assert (root / "diagnostics").is_dir()
    gen = generate(out)
    obj, logs = out / "olean", out / "logs"
    obj.mkdir(parents=True, exist_ok=True)
    logs.mkdir(exist_ok=True)
    shards = sorted(segdir.rglob("by-shard-*.json"))
    seen, dep_hashes = {}, {}
    for f in shards:
        s = json.loads(f.read_text())
        for m, v in s["deps"].items():
            dep_hashes.setdefault(m, set()).add(v["olean_sha256"])
        for m, v in s["segments"].items():
            assert m not in seen, ("duplicate", m)
            seen[m] = v
            o = f.parent / "shard-olean" / f"{m}.olean"
            assert sha(o.read_bytes()) == v["olean_sha256"], m
            assert v["source_sha256"] == sha((gen / f"{m}.lean").read_bytes()), m
            shutil.copyfile(o, obj / f"{m}.olean")
    assert sorted(seen) == sorted(f"ExactSeg{j}" for j in range(NSEG)), len(seen)
    assert all(len(h) == 1 for h in dep_hashes.values()) and set(dep_hashes) == set(SEG_DEPS), dep_hashes
    summary = {"modules": {}, "segments": seen, "shards": [str(f.relative_to(segdir)) for f in shards]}
    for m, _ in CORE + TAIL:
        s = compile_replay(m, gen, obj, logs, root)
        if m in SEG_DEPS:
            assert {s["olean_sha256"]} == dep_hashes[m], ("segment dependency olean differs from shards", m)
        summary["modules"][m] = s
        print(f"MODULE {m} PASS secs={s['total_seconds']} roots={len(s['roots'])}", flush=True)
    subprocess.run(["git", "diff", "--exit-code", "HEAD", "--", "lean"], cwd=ROOT, check=True)
    summary["key_roots"] = KEY_ROOTS
    (out / "by-summary.json").write_text(json.dumps(summary, indent=1))
    print(f"replayed modules: {len(summary['modules'])} + segments {len(seen)}")
    print("BFSS_FIXED52_BY_FINAL_PASS")


if __name__ == "__main__":
    mode, out = sys.argv[1], Path(sys.argv[2]).resolve()
    out.mkdir(parents=True, exist_ok=True)
    if mode == "segments":
        segments(out, int(sys.argv[3]), int(sys.argv[4]))
    elif mode == "final":
        final(out, Path(sys.argv[3]).resolve())
    else:
        {"preflight": preflight, "oai": oai, "restore": restore}[mode](out)
