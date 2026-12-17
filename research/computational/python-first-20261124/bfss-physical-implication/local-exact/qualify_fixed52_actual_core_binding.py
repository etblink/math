"""FIXED52-BI: exact BH closure and actual gauge core binding."""
import json
from pathlib import Path
import re
import subprocess
import sys

from qualify_fixed52_exchange_global import (
    BIN, ROOT, exact_job, download, safe_zip, roots_text, source, restore_binary,
)
from qualify_fixed52_exchange_shards import digest, run, check_roots

BH = "96c167393d9fb2f91dcc934f6616f9a9dd8c9914"
BH_RUN = 49979951873
BH_JOB = 154058429742
BH_ART = 17084076748
BH_SIZE = 254041588
BH_HASH = "2aee707a62dc9eecf6321e5cc8fea0f43453b0889dd9acf8e814563f75f22c74"
PREFIX = "OAI.MathematicalPhysics.BFSS.Contrib.Kotler."
MOD = ROOT + "ActualCoreBinding"
NAMESPACE = "FCP.BFSSFixed52ActualCoreBinding."
ROOTS = ["familyOperator_map","scalar_invariants_of_color_rotation","actualColor_column","actualColor_row","actualColor_coordinates","actualColor_scalar_invariants","family_forward","originalRealK_forward","originalCore_actualGauge_forward","originalSeedCore_actualGauge_forward"]
TEMPLATE = Path(__file__).resolve().with_name("BFSSFixed52ActualCoreBinding.lean")
SENTINEL = "BFSS_FIXED52_BI_ACTUAL_CORE_STRICT_GREEN"

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def restore(e):
    exact_job(BH_RUN, 1, BH_JOB, BH, "fixed52bh", [
        "Frozen exact-source and candidate preflight",
        "Restore exact qualified BG closure",
        "Compile and freshly kernel replay H3 ordered consumer",
        "Preserve exact H3 ordered proof and closure"])
    p = download(e, BH_RUN, BH_ART, BH_SIZE, BH_HASH, f"bfss-fixed52-bh-h3-ordered-binding-{BH}-1")
    union = {}
    with safe_zip(p) as z:
        assert z.read("tested-sha.txt").decode().strip() == BH
        for name in ("environment-sha256.txt", "mathlib-pins.log"):
            assert z.read(name) == (e/name).read_bytes()
        pins = z.read("bh-tested-blobs.txt").decode().splitlines()
        assert len(pins) == len(set(pins)) == 3
        for line in pins:
            _, path = line.split("\t")
            assert git("ls-tree", BH, "--", path) == line
            assert git("ls-tree", "HEAD", "--", path) == line
        assert z.read("bh-restoration.log").decode().strip().endswith(
            "BFSS_FIXED52_BH_BG_CLOSURE_RESTORED_GREEN")
        assert z.read("bh-qualification.log").decode().strip().endswith(
            "BFSS_FIXED52_BH_H3_ORDERED_STRICT_GREEN")
        final = json.loads(z.read("bh-final-hashes.json"))
        restored = json.loads(z.read("donor-bg-final-hashes.json"))
        assert sum(k.endswith(".olean") for k in final) == 1225
        assert sum(k.endswith(".olean") for k in restored) == 1224
        assert all(final.get(k) == h for k, h in restored.items())
        mod = ROOT+"H3OrderedBinding"
        assert {k for k in final.keys()-restored.keys() if k.endswith(".olean")} == {
            BIN+mod.replace(".", "/")+".olean"}
        assert all(re.fullmatch(r"[0-9a-f]{64}", h) for h in final.values())
        receipt = json.loads(z.read("bh-restoration.json"))
        assert receipt["modules"] == 1224 and receipt["run"] == 49965369355
        assert receipt["artifact"] == 17077718439 and receipt["sourcePins"] == 3
        assert receipt["sha256"] == "bb830d9c804bb5797c4fe2d7b8e955787415d6677cc0bf5f81d0b702dffd05a6"
        name = "sources/lean/"+mod.replace(".", "/")+".lean"
        assert z.read(name) == TEMPLATE.with_name("BFSSFixed52H3OrderedBinding.lean").read_bytes()
        roots_text(z.read(mod+".compile.log").decode(),
            ["FCP.BFSSFixed52H3OrderedBinding."+r for r in
             ("mixed_orderedProduct","orderedContract_mix","h3Contraction_mixedK",
              "h3Operator_mixedK","h3Family_mixedK","allFamilies_mixedK")])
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
        for name in ("bh-final-hashes.json","bh-restoration.json","bh-qualification.log",
                     "bh-restoration.log","donor-bg-restoration.json","donor-bg-final-hashes.json"):
            (e/("donor-"+name)).write_bytes(z.read(name))
    p.unlink()
    (e/"bi-restoration.json").write_text(json.dumps({
        "run":BH_RUN,"job":BH_JOB,"artifact":BH_ART,"candidate":BH,
        "sha256":BH_HASH,"modules":1225,"sourcePins":3},indent=2)+"\n")
    print("BFSS_FIXED52_BI_BH_CLOSURE_RESTORED_GREEN", flush=True)

def qualify(e):
    s = TEMPLATE.read_text()
    assert re.findall(r"(?m)^import (\S+)$",s) == [
        ROOT+"H3OrderedBinding",
        PREFIX+"BFSSFixed52GaugeScalars"]
    assert re.findall(r"(?m)^#print axioms (\S+)$",s) == ROOTS
    assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s)
    assert "set_option autoImplicit false" in s and "set_option warningAsError true" in s
    assert (e/"bi-restoration.json").exists()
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
    union = json.loads((e/"donor-bh-final-hashes.json").read_text())
    for suff in ("",".private",".server"):
        f = Path(str(dst)+suff)
        if f.exists():
            key = str(f.relative_to("lean"))
            restore = e/"compiled"/key
            assert key not in union and not restore.exists()
            restore.parent.mkdir(parents=True,exist_ok=True)
            restore.write_bytes(f.read_bytes())
            union[key] = digest(f)
    assert sum(k.endswith(".olean") for k in union) == 1226
    for k,v in union.items():
        assert digest(Path("lean")/k) == digest(e/"compiled"/k) == v
    subprocess.run(["git","diff","--exit-code","HEAD","--","lean"],check=True)
    (e/"bi-final-hashes.json").write_text(json.dumps(union,indent=2)+"\n")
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
