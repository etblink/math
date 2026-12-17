"""FIXED52-BG: exact BF closure and literal H3 color tensor transport."""
import json
from pathlib import Path
import re
import subprocess
import sys

from qualify_fixed52_exchange_global import (
    BIN, ROOT, exact_job, download, safe_zip, roots_text, source, restore_binary,
)
from qualify_fixed52_exchange_shards import digest, run, check_roots

BF = "d413a06d2922d1bc59c72bd362af9739bc280b90"
BF_RUN = 49936422439
BF_JOB = 153912980909
BF_ART = 17064734351
BF_SIZE = 253819493
BF_HASH = "d9f54365e8a113b2794c4fa255334ed0e4304dce71da111a6d2e09cc8c7adbd5"
PREFIX = "OAI.MathematicalPhysics.BFSS.Contrib.Kotler."
MOD = ROOT + "H3ColorTensor"
NAMESPACE = "FCP.BFSSFixed52H3ColorTensor."
ROOTS = ["rotate3_pure","rotate3_symCube","colorCube_covariant","trace_rotate3","rotate3_insertFirst","traceColor_covariant","projected_covariant","h3ProjectedTrace_color","orderedH3Tensor_color"]
TEMPLATE = Path(__file__).resolve().with_name("BFSSFixed52H3ColorTensor.lean")
SENTINEL = "BFSS_FIXED52_BG_H3_COLOR_TENSOR_STRICT_GREEN"

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def restore(e):
    exact_job(BF_RUN, 1, BF_JOB, BF, "fixed52bf", [
        "Frozen exact-source and candidate preflight",
        "Restore exact qualified BE closure",
        "Compile and freshly kernel replay ordered color consumer",
        "Preserve exact color proof and closure"])
    p = download(e, BF_RUN, BF_ART, BF_SIZE, BF_HASH, f"bfss-fixed52-bf-color-square-{BF}-1")
    union = {}
    with safe_zip(p) as z:
        assert z.read("tested-sha.txt").decode().strip() == BF
        for name in ("environment-sha256.txt", "mathlib-pins.log"):
            assert z.read(name) == (e/name).read_bytes()
        pins = z.read("bf-tested-blobs.txt").decode().splitlines()
        assert len(pins) == len(set(pins)) == 3
        for line in pins:
            _, path = line.split("\t")
            assert git("ls-tree", BF, "--", path) == line
            assert git("ls-tree", "HEAD", "--", path) == line
        assert z.read("bf-restoration.log").decode().strip().endswith(
            "BFSS_FIXED52_BF_BE_CLOSURE_RESTORED_GREEN")
        assert z.read("bf-qualification.log").decode().strip().endswith(
            "BFSS_FIXED52_BF_COLOR_SQUARE_STRICT_GREEN")
        final = json.loads(z.read("bf-final-hashes.json"))
        restored = json.loads(z.read("donor-be-final-hashes.json"))
        assert sum(k.endswith(".olean") for k in final) == 1223
        assert sum(k.endswith(".olean") for k in restored) == 1222
        assert all(final.get(k) == h for k, h in restored.items())
        mod = ROOT+"ColorSquareBinding"
        assert {k for k in final.keys()-restored.keys() if k.endswith(".olean")} == {
            BIN+mod.replace(".", "/")+".olean"}
        assert all(re.fullmatch(r"[0-9a-f]{64}", h) for h in final.values())
        receipt = json.loads(z.read("bf-restoration.json"))
        assert receipt["modules"] == 1222 and receipt["run"] == 49907672429
        assert receipt["artifact"] == 17053295567 and receipt["sourcePins"] == 3
        assert receipt["sha256"] == "f27258f325759e30995375618a8bcca9820917fa72a3c127bd3f4f22fea7c9ce"
        name = "sources/lean/"+mod.replace(".", "/")+".lean"
        assert z.read(name) == TEMPLATE.with_name("BFSSFixed52ColorSquareBinding.lean").read_bytes()
        roots_text(z.read(mod+".compile.log").decode(),
            ["FCP.BFSSFixed52ColorSquareBinding."+r for r in
             ("mixed_pair_sum","mixBoth_square_sum","antisym_mixBoth","strictSquare_half_full",
              "antisym_strictSquare_invariant","colorEntry_mixBoth","colorSquare_mixedK",
              "coreZ_mixedK","lowFamilies_mixedK")])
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
        for name in ("bf-final-hashes.json","bf-restoration.json","bf-qualification.log",
                     "bf-restoration.log","donor-be-restoration.json","donor-be-final-hashes.json"):
            (e/("donor-"+name)).write_bytes(z.read(name))
    p.unlink()
    (e/"bg-restoration.json").write_text(json.dumps({
        "run":BF_RUN,"job":BF_JOB,"artifact":BF_ART,"candidate":BF,
        "sha256":BF_HASH,"modules":1223,"sourcePins":3},indent=2)+"\n")
    print("BFSS_FIXED52_BG_BF_CLOSURE_RESTORED_GREEN", flush=True)

def qualify(e):
    s = TEMPLATE.read_text()
    assert re.findall(r"(?m)^import (\S+)$",s) == [
        ROOT+"ColorSquareBinding",
        PREFIX+"BFSSFixed52H3Trace"]
    assert re.findall(r"(?m)^#print axioms (\S+)$",s) == ROOTS
    assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s)
    assert "set_option autoImplicit false" in s and "set_option warningAsError true" in s
    assert (e/"bg-restoration.json").exists()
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
    union = json.loads((e/"donor-bf-final-hashes.json").read_text())
    for suff in ("",".private",".server"):
        f = Path(str(dst)+suff)
        if f.exists():
            key = str(f.relative_to("lean"))
            restore = e/"compiled"/key
            assert key not in union and not restore.exists()
            restore.parent.mkdir(parents=True,exist_ok=True)
            restore.write_bytes(f.read_bytes())
            union[key] = digest(f)
    assert sum(k.endswith(".olean") for k in union) == 1224
    for k,v in union.items():
        assert digest(Path("lean")/k) == digest(e/"compiled"/k) == v
    subprocess.run(["git","diff","--exit-code","HEAD","--","lean"],check=True)
    (e/"bg-final-hashes.json").write_text(json.dumps(union,indent=2)+"\n")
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
