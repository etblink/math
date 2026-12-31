#!/usr/bin/env python3
"""Regenerates the 6107 Lean modules of the closure of `Fixed52End` that are in no commit, with the unmodified historical generators.

    python3 -I tools/recover_sources.py OUT                      # OUT must not exist; needs node on PATH; about 20 seconds, no network, no Lean
    python3 -I tools/recover_sources.py OUT --unpack             # the same tree from data/generated_sources.tar.xz, without the generators
    python3 -I tools/recover_sources.py OUT --pack=FILE.tar.xz   # also writes the tree as a tar file with fixed order, owner and time

OUT/src/**.lean      the modules, laid out as below `lean/`
OUT/manifest.json    per module: generator family and SHA-256; and the Git blob of every generator and input file

Steps (qualified ancestry in parentheses):
  bytes     generate_fixed52_byte_shard.generate, 64 shards                 (AE, AG; replayed AF, AH)   Fixed52Generated.*
  blocks    generate_fixed52_block_checks.generate                          (AI)                        Fixed52BlockChecks.*
  planes    assemble_fixed52_global.emit                                    (AJ)                        BFSSFixed52GlobalPlane0-7, GlobalAudit, GlobalConsumer
  templates generate_fixed52_color_template_library.mjs                     (AO)                        Fixed52ColorTemplates.*
  groups    generate_fixed52_color_partition_pilot.generate + transformed   (AW)                        Fixed52ColorPartitionFull.G*
  plane01   qualify_fixed52_color_global_assembly.generate_global           (AX)                        Fixed52ColorPartitionFull.Global*
  exchange  generate_fixed52_exchange_shards.mjs + patch_assembly           (BA)                        Fixed52ExchangeChunks.B*, T*, Shard*
  exglobal  qualify_fixed52_exchange_global.global_source                   (BB)                        Fixed52ExchangeChunks.GlobalExchange, GlobalConsumer
The generators are imported and called, never edited. For `generate_global` and `emit`, which write a file and then call Lean, only the writing part is used:
the calls that start a process are replaced by functions that do nothing. Everything here is data for Lean and has no proof value."""
import hashlib, importlib, io, json, os, re, shutil, subprocess, sys, tarfile, tempfile
from pathlib import Path

HERE = Path(__file__).resolve(); ROOT = HERE.parents[3]
LE = ROOT / "research/computational/python-first-20261124/bfss-physical-implication/local-exact"
KOT = "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/"
SEED = KOT + "BFSSFixed52SeedData.lean"
INPUTS = [SEED, KOT + "SU2RealGammaProbe.lean"] + [str((LE / n).relative_to(ROOT)) for n in """generate_fixed52_active_buckets.py generate_fixed52_byte_shard.py
 generate_fixed52_block_checks.py assemble_fixed52_global.py transfer_fixed52_byte_shards_r2.py verify_fixed52_byte_shard.py generate_fixed52_color_template_library.mjs generate_fixed52_color_partition_pilot.py
 qualify_fixed52_color_template_library.py qualify_fixed52_color_partition_shards.py qualify_fixed52_color_global_assembly.py generate_fixed52_exchange_shards.mjs
 qualify_fixed52_exchange_shards.py recover_fixed52_exchange_shards.py qualify_fixed52_exchange_global.py""".split()]
FORBIDDEN = re.compile(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|extern|maxHeartbeats)\b")
sys.dont_write_bytecode = True


def blob(b):
    return hashlib.sha1(b"blob %d\0" % len(b) + b).hexdigest()


def main(out):
    out.mkdir(parents=True)
    src, found = out / "src", {}

    def put(family, rel, data):
        rel = str(rel).removeprefix("lean/")
        f = src / rel
        if rel in found:                                                  # the same source block is emitted by several shards
            assert f.read_bytes() == data, rel
            return
        assert not FORBIDDEN.search(data.decode()), rel
        assert not (ROOT / "lean" / rel).exists() or (ROOT / "lean" / rel).read_bytes() == data, rel
        f.parent.mkdir(parents=True, exist_ok=True); f.write_bytes(data)
        found[rel] = {"module": rel.removesuffix(".lean").replace("/", "."), "family": family, "sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)}

    with tempfile.TemporaryDirectory() as d:
        w = Path(d)
        # A private copy of the paths that the generators read and write, so that the checkout is not touched.
        for p in INPUTS:
            (w / p).parent.mkdir(parents=True, exist_ok=True); shutil.copyfile(ROOT / p, w / p)
        ex = Path("lean/diagnostics/Fixed52ExchangeChunks")
        shutil.copytree(ROOT / ex, w / ex)                                # the committed pilot files B/T 036, 041, 050
        os.chdir(w)
        sys.path.insert(0, str(w / LE.relative_to(ROOT)))
        mod = importlib.import_module

        byte = mod("generate_fixed52_byte_shard")
        for s in range(64):
            byte.generate(w, w / f"byte{s}", s, False)
            for m in json.loads((w / f"byte{s}/manifest.json").read_text())["modules"]:
                put("bytes", m["path"], (w / f"byte{s}" / m["path"]).read_bytes())
            shutil.rmtree(w / f"byte{s}")

        mod("generate_fixed52_block_checks").generate(w, w / "blocks")
        for m in json.loads((w / "blocks/manifest.json").read_text()):
            put("blocks", m["path"], (w / "blocks" / m["path"]).read_bytes())

        (w / "planes/diagnostics").mkdir(parents=True); (w / "e1").mkdir()
        mod("assemble_fixed52_global").emit(w / "planes", w / "e1")
        for f in sorted((w / "planes/diagnostics").iterdir()):
            put("planes", f.relative_to(w / "planes"), f.read_bytes())

        tpl = mod("qualify_fixed52_color_template_library")
        for n in ("generated", "generated-repeat"):
            subprocess.run(["node", str(LE.relative_to(ROOT) / "generate_fixed52_color_template_library.mjs"), SEED, str(w / "e2" / n)], check=True)
        shutil.copytree(w / "e2/generated", tpl.SOURCE_DIR); (tpl.SOURCE_DIR / "manifest.json").unlink()
        for f in sorted(tpl.SOURCE_DIR.iterdir()):
            put("templates", f, f.read_bytes())

        aw = mod("qualify_fixed52_color_partition_shards")
        groups, _ = aw.independent_inventory()
        for s in range(8):
            aw.prepare(w / "e2", s)
            for f in sorted(aw.DIR.rglob("*.lean")):
                put("groups", f, f.read_bytes())
            shutil.rmtree(aw.DIR)

        ax = mod("qualify_fixed52_color_global_assembly")

        ax.compiled_path, ax.run, ax.check_roots, ax.digest, ax.shutil = (lambda m: Out()), (lambda *a: None), (lambda *a: None), (lambda p: ""), NoCopy()
        aw.DIR.mkdir(); (w / "e3").mkdir()
        ax.generate_global(w / "e3", groups)
        for f in sorted(aw.DIR.iterdir()):
            put("plane01", f, f.read_bytes())

        ba, rec = mod("qualify_fixed52_exchange_shards"), mod("recover_fixed52_exchange_shards")
        receipts = []
        for s in range(8):
            e = w / f"ex{s}"; e.mkdir()
            ba.prepare(e, s)
            m, _ = ba.manifest(e, s); rec.patch_assembly(e, s, m); m, _ = ba.manifest(e, s)
            for x in m["modules"]:
                put("exchange", x["path"], (e / "generated" / x["path"]).read_bytes())
            receipts.append({"summary": {"blocks": m["blocks"]}})
        for n, s, _ in mod("qualify_fixed52_exchange_global").global_source(w, receipts):
            put("exglobal", n.replace(".", "/") + ".lean", s.encode())
        loaded = {str(Path(x.__file__).relative_to(w)) for x in sys.modules.values() if str(getattr(x, "__file__", "") or "").startswith(str(w))}
        assert loaded == {p for p in INPUTS if p.endswith(".py")}, loaded ^ {p for p in INPUTS if p.endswith(".py")}      # the pins cover every generator that ran
        os.chdir("/")
    man = {"inputs": {p: blob((ROOT / p).read_bytes()) for p in INPUTS}, "node": subprocess.run(["node", "--version"], capture_output=True, text=True).stdout.strip(), "python": sys.version.split()[0],
           "modules": dict(sorted(((v.pop("module"), v) for v in found.values())))}
    (out / "manifest.json").write_text(json.dumps(man, indent=0, sort_keys=True) + "\n")
    print(len(found), "modules", sum(v["bytes"] for v in found.values()), "bytes", "digest", hashlib.sha256("".join(f"{v['sha256']}  {m}\n" for m, v in man["modules"].items()).encode()).hexdigest())


class Out:
    """Stands for the path of a compiled file."""
    parent = property(lambda s: s); name = "x"
    def exists(self): return False
    def mkdir(self, **k): pass
    def relative_to(self, p): return "x"


class NoCopy:
    def copyfile(self, *a): pass


def pack(out, f):
    names = ["manifest.json"] + sorted(str(p.relative_to(out)) for p in (out / "src").rglob("*.lean"))
    with tarfile.open(f, "w:xz", preset=9, format=tarfile.USTAR_FORMAT) as t:
        for n in names:
            d = (out / n).read_bytes(); i = tarfile.TarInfo(n); i.size = len(d); i.mode = 0o644
            t.addfile(i, io.BytesIO(d))


def unpack(out, f):
    out.mkdir(parents=True)
    with tarfile.open(f, "r:xz") as t:
        t.extractall(out, filter="data")
    man = json.loads((out / "manifest.json").read_text())["modules"]
    files = {str(p.relative_to(out / "src")).removesuffix(".lean").replace("/", "."): hashlib.sha256(p.read_bytes()).hexdigest() for p in (out / "src").rglob("*") if p.is_file()}
    assert files == {m: v["sha256"] for m, v in man.items()}
    print(len(files), "modules unpacked")


if __name__ == "__main__":
    o = Path(sys.argv[1]).resolve()
    if "--unpack" in sys.argv:
        unpack(o, HERE.parents[1] / "data/generated_sources.tar.xz")
    else:
        main(o)
    for a in sys.argv[2:]:
        if a.startswith("--pack="): pack(o, Path(a[7:]))
