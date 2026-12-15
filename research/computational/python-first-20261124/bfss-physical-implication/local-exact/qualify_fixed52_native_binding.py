"""FIXED52-BC: consume the exact BB archive; no arithmetic rebuild."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from qualify_fixed52_exchange_global import (
    BIN, ROOT, NS, exact_job, download, safe_zip, roots_text,
    source, restore_binary, global_source, sha,
)
from qualify_fixed52_exchange_shards import digest, run, check_roots

BB = "bdd585d6eff4b428622ca25d7d4e7d0946339c88"
BB_RUN = 49663197362
BB_JOB = 152967138139
BB_ART = 16937887790
BB_SIZE = 260749160
BB_HASH = "386012f2c19eccf7abf3c9718af9b936f267e6ba198f8bfb91790270ad216734"
MOD = "diagnostics.Fixed52ExchangeChunks.NativeBinding"
NAMESPACE = "FCP.BFSSFixed52NativeBinding."
ROOTS = ["frozenPacked_nonzero", "frozenFiber_nonzero",
         "frozenFiber_two_generators_zero", "frozenFiber_nonzero_two_generators"]
TEMPLATE = Path(__file__).resolve().with_name("BFSSFixed52NativeBinding.lean")
SENTINEL = "BFSS_FIXED52_BC_NATIVE_TWO_GENERATORS_STRICT_GREEN"

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def restore(e):
    exact_job(BB_RUN, 1, BB_JOB, BB, "fixed52bb", [
        "Frozen exact-source and candidate preflight",
        "Restore exact BA and AX global proof closure",
        "Compile and freshly kernel replay literal two-plane cancellation",
        "Preserve exact global proof and closure"])
    p = download(e, BB_RUN, BB_ART, BB_SIZE, BB_HASH, f"bfss-fixed52-bb-global-{BB}-1")
    union = {}
    with safe_zip(p) as z:
        assert z.read("tested-sha.txt").decode().strip() == BB
        for name in ("environment-sha256.txt", "mathlib-pins.log"):
            assert z.read(name) == (e/name).read_bytes()
        pins = z.read("tested-blobs.txt").decode().splitlines()
        assert len(pins) == len(set(pins)) == 58
        for line in pins:
            _, path = line.split("\t")
            assert git("ls-tree", BB, "--", path) == line
            assert git("ls-tree", "HEAD", "--", path) == line
        assert z.read("bb-restoration.log").decode().strip().endswith(
            "BFSS_FIXED52_BB_RESTORED_EXACT_CLOSURE_GREEN")
        assert z.read("bb-qualification.log").decode().strip().endswith(
            "BFSS_FIXED52_BB_LITERAL_TWO_PLANES_STRICT_GREEN")
        final = json.loads(z.read("bb-final-hashes.json"))
        restored = json.loads(z.read("bb-restored-hashes.json"))
        assert sum(k.endswith(".olean") for k in final) == 1219
        assert sum(k.endswith(".olean") for k in restored) == 1217
        assert all(final.get(k) == h for k, h in restored.items())
        assert {k for k in final.keys()-restored.keys() if k.endswith(".olean")} == {
            BIN+(ROOT+n).replace(".", "/")+".olean" for n in ("GlobalExchange","GlobalConsumer")}
        assert all(re.fullmatch(r"[0-9a-f]{64}", h) for h in final.values())
        receipts = json.loads(z.read("bb-ba-receipts.json"))
        assert sorted(r["shard"] for r in receipts) == list(range(8))
        blocks = [b for r in receipts for b in r["summary"]["blocks"]]
        assert sorted(blocks) == list(range(256))
        assert sum(r["summary"]["records"] for r in receipts) == 19136
        for mod, s, roots in global_source(e, receipts):
            name = "sources/lean/"+mod.replace(".", "/")+".lean"
            assert z.read(name) == s.encode()
            roots_text(z.read(mod+".compile.log").decode(), roots)
            assert "replaying "+mod in z.read(mod+".replay.log").decode()
            assert re.fullmatch(r"wall_seconds=[0-9.]+ max_rss_kib=\d+ exit=0",
                                z.read(mod+"-time.txt").decode().strip())
        for name in z.namelist():
            if name.startswith("sources/lean/") and name.endswith(".lean"):
                mod = name.removeprefix("sources/lean/").removesuffix(".lean").replace("/", ".")
                assert BIN+mod.replace(".", "/")+".olean" in final
                source(e, mod, z.read(name))
        for rel,h in final.items():
            assert rel.endswith((".olean", ".olean.private", ".olean.server"))
            restore_binary(e, rel, h, z.read("compiled/"+rel), union)
        assert union == final
        for name in ("bb-final-hashes.json","bb-restored-hashes.json","bb-ba-receipts.json",
                     "bb-ax-receipt.json","bb-qualification.log","bb-restoration.log"):
            (e/("donor-"+name)).write_bytes(z.read(name))
    p.unlink()
    (e/"bc-restoration.json").write_text(json.dumps({
        "run":BB_RUN,"job":BB_JOB,"artifact":BB_ART,"candidate":BB,
        "sha256":BB_HASH,"modules":1219,"sourcePins":58},indent=2)+"\n")
    print("BFSS_FIXED52_BC_BB_CLOSURE_RESTORED_GREEN", flush=True)

def qualify(e):
    s = TEMPLATE.read_text()
    assert re.findall(r"(?m)^import (\S+)$",s) == [
        ROOT+"GlobalConsumer",
        "OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSMSYPackedColor"]
    assert re.findall(r"(?m)^#print axioms (\S+)$",s) == ROOTS
    assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s)
    assert "set_option autoImplicit false" in s and "set_option warningAsError true" in s
    assert (e/"bc-restoration.json").exists()
    source(e, MOD, s.encode())
    rel = Path(MOD.replace(".", "/")+".lean")
    out = Path(BIN)/rel.with_suffix(".olean")
    dst = Path("lean")/out
    assert not dst.exists()
    dst.parent.mkdir(parents=True,exist_ok=True)
    run(["/usr/bin/time","-f","wall_seconds=%e max_rss_kib=%M exit=%x",
         "-o",str(e/(MOD+"-time.txt")),"timeout","--kill-after=10s","300s",
         "lake","env","lean","-R",".","-DElab.async=false","-DautoImplicit=false",
         "-DwarningAsError=true","-o",str(out),str(rel)],e/(MOD+".compile.log"),"lean")
    check_roots(e/(MOD+".compile.log"),[NAMESPACE+r for r in ROOTS])
    h = digest(dst)
    run(["timeout","--kill-after=10s","300s","lake","env","leanchecker","-v",MOD],
        e/(MOD+".replay.log"),"lean")
    assert "replaying "+MOD in (e/(MOD+".replay.log")).read_text()
    assert digest(dst) == h
    union = json.loads((e/"donor-bb-final-hashes.json").read_text())
    for suff in ("",".private",".server"):
        f = Path(str(dst)+suff)
        if f.exists():
            key = str(f.relative_to("lean"))
            restore = e/"compiled"/key
            assert key not in union and not restore.exists()
            restore.parent.mkdir(parents=True,exist_ok=True)
            restore.write_bytes(f.read_bytes())
            union[key] = digest(f)
    assert sum(k.endswith(".olean") for k in union) == 1220
    for k,v in union.items():
        assert digest(Path("lean")/k) == digest(e/"compiled"/k) == v
    subprocess.run(["git","diff","--exit-code","HEAD","--","lean"],check=True)
    (e/"bc-final-hashes.json").write_text(json.dumps(union,indent=2)+"\n")
    print(SENTINEL, flush=True)

if __name__ == "__main__":
    op, directory = sys.argv[1:]
    e = Path(directory).resolve()
    if op == "restore":
        restore(e)
    elif op == "qualify":
        qualify(e)
    else:
        raise ValueError(op)
