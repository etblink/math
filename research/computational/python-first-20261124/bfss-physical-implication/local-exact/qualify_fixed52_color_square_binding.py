"""FIXED52-BF: exact BE closure and ordered color-square transport."""
import json
from pathlib import Path
import re
import subprocess
import sys

from qualify_fixed52_exchange_global import (
    BIN, ROOT, exact_job, download, safe_zip, roots_text, source, restore_binary,
)
from qualify_fixed52_exchange_shards import digest, run, check_roots

BE = "de0a4547690720608a725443affc73656e844922"
BE_RUN = 49907672429
BE_JOB = 153811891985
BE_ART = 17053295567
BE_SIZE = 253690815
BE_HASH = "f27258f325759e30995375618a8bcca9820917fa72a3c127bd3f4f22fea7c9ce"
PREFIX = "OAI.MathematicalPhysics.BFSS.Contrib.Kotler."
MOD = ROOT + "ColorSquareBinding"
NAMESPACE = "FCP.BFSSFixed52ColorSquareBinding."
ROOTS = ["mixed_pair_sum","mixBoth_square_sum","antisym_mixBoth","strictSquare_half_full","antisym_strictSquare_invariant","colorEntry_mixBoth","colorSquare_mixedK","coreZ_mixedK","lowFamilies_mixedK"]
TEMPLATE = Path(__file__).resolve().with_name("BFSSFixed52ColorSquareBinding.lean")
SENTINEL = "BFSS_FIXED52_BF_COLOR_SQUARE_STRICT_GREEN"

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def restore(e):
    exact_job(BE_RUN, 1, BE_JOB, BE, "fixed52be", [
        "Frozen exact-source and candidate preflight",
        "Restore exact qualified BD closure",
        "Compile and freshly kernel replay seed and K consumer",
        "Preserve exact seed K proof and closure"])
    p = download(e, BE_RUN, BE_ART, BE_SIZE, BE_HASH, f"bfss-fixed52-be-seed-k-{BE}-1")
    union = {}
    with safe_zip(p) as z:
        assert z.read("tested-sha.txt").decode().strip() == BE
        for name in ("environment-sha256.txt", "mathlib-pins.log"):
            assert z.read(name) == (e/name).read_bytes()
        pins = z.read("be-tested-blobs.txt").decode().splitlines()
        assert len(pins) == len(set(pins)) == 3
        for line in pins:
            _, path = line.split("\t")
            assert git("ls-tree", BE, "--", path) == line
            assert git("ls-tree", "HEAD", "--", path) == line
        assert z.read("be-restoration.log").decode().strip().endswith(
            "BFSS_FIXED52_BE_BD_CLOSURE_RESTORED_GREEN")
        assert z.read("be-qualification.log").decode().strip().endswith(
            "BFSS_FIXED52_BE_SEED_K_STRICT_GREEN")
        final = json.loads(z.read("be-final-hashes.json"))
        restored = json.loads(z.read("donor-bd-final-hashes.json"))
        assert sum(k.endswith(".olean") for k in final) == 1222
        assert sum(k.endswith(".olean") for k in restored) == 1221
        assert all(final.get(k) == h for k, h in restored.items())
        mod = ROOT+"SeedKBinding"
        assert {k for k in final.keys()-restored.keys() if k.endswith(".olean")} == {
            BIN+mod.replace(".", "/")+".olean"}
        assert all(re.fullmatch(r"[0-9a-f]{64}", h) for h in final.values())
        receipt = json.loads(z.read("be-restoration.json"))
        assert receipt["modules"] == 1221 and receipt["run"] == 49746836518
        assert receipt["artifact"] == 16977356546 and receipt["sourcePins"] == 3
        assert receipt["sha256"] == "e962d2ed7dd5332a7915568a2d383017e94d6ee1acbb9b2105a0bbd348e43bbd"
        name = "sources/lean/"+mod.replace(".", "/")+".lean"
        assert z.read(name) == TEMPLATE.with_name("BFSSFixed52SeedKBinding.lean").read_bytes()
        roots_text(z.read(mod+".compile.log").decode(),
            ["FCP.BFSSFixed52SeedKBinding."+r for r in
             ("originalSeed_eq_scaled_frozen","originalSeed_actualGauge_fixed","spinPair_reverse",
              "originalTrialK_eq_twice_spinPair","originalTrialK_signed","originalTrialK_actualGauge_forward")])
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
        for name in ("be-final-hashes.json","be-restoration.json","be-qualification.log",
                     "be-restoration.log","donor-bd-restoration.json","donor-bd-final-hashes.json"):
            (e/("donor-"+name)).write_bytes(z.read(name))
    p.unlink()
    (e/"bf-restoration.json").write_text(json.dumps({
        "run":BE_RUN,"job":BE_JOB,"artifact":BE_ART,"candidate":BE,
        "sha256":BE_HASH,"modules":1222,"sourcePins":3},indent=2)+"\n")
    print("BFSS_FIXED52_BF_BE_CLOSURE_RESTORED_GREEN", flush=True)

def qualify(e):
    s = TEMPLATE.read_text()
    assert re.findall(r"(?m)^import (\S+)$",s) == [
        ROOT+"SeedKBinding",
        PREFIX+"BFSSFixed52YukawaCovariance"]
    assert re.findall(r"(?m)^#print axioms (\S+)$",s) == ROOTS
    assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s)
    assert "set_option autoImplicit false" in s and "set_option warningAsError true" in s
    assert (e/"bf-restoration.json").exists()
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
    union = json.loads((e/"donor-be-final-hashes.json").read_text())
    for suff in ("",".private",".server"):
        f = Path(str(dst)+suff)
        if f.exists():
            key = str(f.relative_to("lean"))
            restore = e/"compiled"/key
            assert key not in union and not restore.exists()
            restore.parent.mkdir(parents=True,exist_ok=True)
            restore.write_bytes(f.read_bytes())
            union[key] = digest(f)
    assert sum(k.endswith(".olean") for k in union) == 1223
    for k,v in union.items():
        assert digest(Path("lean")/k) == digest(e/"compiled"/k) == v
    subprocess.run(["git","diff","--exit-code","HEAD","--","lean"],check=True)
    (e/"bf-final-hashes.json").write_text(json.dumps(union,indent=2)+"\n")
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
