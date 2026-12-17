"""FIXED52-BH: exact BG closure and ordered H3 operator contraction."""
import json
from pathlib import Path
import re
import subprocess
import sys

from qualify_fixed52_exchange_global import (
    BIN, ROOT, exact_job, download, safe_zip, roots_text, source, restore_binary,
)
from qualify_fixed52_exchange_shards import digest, run, check_roots

BG = "3c16669923b79d90c5efd53dae63a8b9e7959d72"
BG_RUN = 49965369355
BG_JOB = 154010369020
BG_ART = 17077718439
BG_SIZE = 253961815
BG_HASH = "bb830d9c804bb5797c4fe2d7b8e955787415d6677cc0bf5f81d0b702dffd05a6"
PREFIX = "OAI.MathematicalPhysics.BFSS.Contrib.Kotler."
MOD = ROOT + "H3OrderedBinding"
NAMESPACE = "FCP.BFSSFixed52H3OrderedBinding."
ROOTS = ["mixed_orderedProduct","orderedContract_mix","h3Contraction_mixedK","h3Operator_mixedK","h3Family_mixedK","allFamilies_mixedK"]
TEMPLATE = Path(__file__).resolve().with_name("BFSSFixed52H3OrderedBinding.lean")
SENTINEL = "BFSS_FIXED52_BH_H3_ORDERED_STRICT_GREEN"

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def restore(e):
    exact_job(BG_RUN, 1, BG_JOB, BG, "fixed52bg", [
        "Frozen exact-source and candidate preflight",
        "Restore exact qualified BF closure",
        "Compile and freshly kernel replay H3 color tensor consumer",
        "Preserve exact H3 tensor proof and closure"])
    p = download(e, BG_RUN, BG_ART, BG_SIZE, BG_HASH, f"bfss-fixed52-bg-h3-color-tensor-{BG}-1")
    union = {}
    with safe_zip(p) as z:
        assert z.read("tested-sha.txt").decode().strip() == BG
        for name in ("environment-sha256.txt", "mathlib-pins.log"):
            assert z.read(name) == (e/name).read_bytes()
        pins = z.read("bg-tested-blobs.txt").decode().splitlines()
        assert len(pins) == len(set(pins)) == 3
        for line in pins:
            _, path = line.split("\t")
            assert git("ls-tree", BG, "--", path) == line
            assert git("ls-tree", "HEAD", "--", path) == line
        assert z.read("bg-restoration.log").decode().strip().endswith(
            "BFSS_FIXED52_BG_BF_CLOSURE_RESTORED_GREEN")
        assert z.read("bg-qualification.log").decode().strip().endswith(
            "BFSS_FIXED52_BG_H3_COLOR_TENSOR_STRICT_GREEN")
        final = json.loads(z.read("bg-final-hashes.json"))
        restored = json.loads(z.read("donor-bf-final-hashes.json"))
        assert sum(k.endswith(".olean") for k in final) == 1224
        assert sum(k.endswith(".olean") for k in restored) == 1223
        assert all(final.get(k) == h for k, h in restored.items())
        mod = ROOT+"H3ColorTensor"
        assert {k for k in final.keys()-restored.keys() if k.endswith(".olean")} == {
            BIN+mod.replace(".", "/")+".olean"}
        assert all(re.fullmatch(r"[0-9a-f]{64}", h) for h in final.values())
        receipt = json.loads(z.read("bg-restoration.json"))
        assert receipt["modules"] == 1222 and receipt["run"] == 49936422439
        assert receipt["artifact"] == 17064734351 and receipt["sourcePins"] == 3
        assert receipt["sha256"] == "d9f54365e8a113b2794c4fa255334ed0e4304dce71da111a6d2e09cc8c7adbd5"
        name = "sources/lean/"+mod.replace(".", "/")+".lean"
        assert z.read(name) == TEMPLATE.with_name("BFSSFixed52H3ColorTensor.lean").read_bytes()
        roots_text(z.read(mod+".compile.log").decode(),
            ["FCP.BFSSFixed52H3ColorTensor."+r for r in
             ("rotate3_pure","rotate3_symCube","colorCube_covariant","trace_rotate3",
              "rotate3_insertFirst","traceColor_covariant","projected_covariant",
              "h3ProjectedTrace_color","orderedH3Tensor_color")])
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
        for name in ("bg-final-hashes.json","bg-restoration.json","bg-qualification.log",
                     "bg-restoration.log","donor-bf-restoration.json","donor-bf-final-hashes.json"):
            (e/("donor-"+name)).write_bytes(z.read(name))
    p.unlink()
    (e/"bh-restoration.json").write_text(json.dumps({
        "run":BG_RUN,"job":BG_JOB,"artifact":BG_ART,"candidate":BG,
        "sha256":BG_HASH,"modules":1224,"sourcePins":3},indent=2)+"\n")
    print("BFSS_FIXED52_BH_BG_CLOSURE_RESTORED_GREEN", flush=True)

def qualify(e):
    s = TEMPLATE.read_text()
    assert re.findall(r"(?m)^import (\S+)$",s) == [
        ROOT+"H3ColorTensor",
        PREFIX+"BFSSFixed52H3Covariance"]
    assert re.findall(r"(?m)^#print axioms (\S+)$",s) == ROOTS
    assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s)
    assert "set_option autoImplicit false" in s and "set_option warningAsError true" in s
    assert (e/"bh-restoration.json").exists()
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
    union = json.loads((e/"donor-bg-final-hashes.json").read_text())
    for suff in ("",".private",".server"):
        f = Path(str(dst)+suff)
        if f.exists():
            key = str(f.relative_to("lean"))
            restore = e/"compiled"/key
            assert key not in union and not restore.exists()
            restore.parent.mkdir(parents=True,exist_ok=True)
            restore.write_bytes(f.read_bytes())
            union[key] = digest(f)
    assert sum(k.endswith(".olean") for k in union) == 1225
    for k,v in union.items():
        assert digest(Path("lean")/k) == digest(e/"compiled"/k) == v
    subprocess.run(["git","diff","--exit-code","HEAD","--","lean"],check=True)
    (e/"bh-final-hashes.json").write_text(json.dumps(union,indent=2)+"\n")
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
