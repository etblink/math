"""FIXED52-BJ: exact BI closure and Gaussian sphere profile gauge invariance."""
import json
from pathlib import Path
import re
import subprocess
import sys

from qualify_fixed52_exchange_global import (
    BIN, ROOT, exact_job, download, safe_zip, roots_text, source, restore_binary,
)
from qualify_fixed52_exchange_shards import digest, run, check_roots

BI = "b8f9205f40ed48b7bddb76ebd5eef35ca7988410"
BI_RUN = 49991489386
BI_JOB = 154095975700
BI_ART = 17089486009
BI_SIZE = 254167501
BI_HASH = "ef8644f59abd05f4daa2bc943e51e28a2915dea4e9277c56b70423a3b5ae034b"
PREFIX = "OAI.MathematicalPhysics.BFSS.Contrib.Kotler."
MOD = ROOT + "ProfileBinding"
NAMESPACE = "FCP.BFSSFixed52ProfileBinding."
ROOTS = ["radialCone_preimage","sphereArea_map","profileSphere_preserving","actualAxis_apply","projectionSq_actualGauge","profileQuadratic_actualGauge","gaussianProfile_actualGauge"]
TEMPLATE = Path(__file__).resolve().with_name("BFSSFixed52ProfileBinding.lean")
SENTINEL = "BFSS_FIXED52_BJ_PROFILE_STRICT_GREEN"

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def restore(e):
    exact_job(BI_RUN, 1, BI_JOB, BI, "fixed52bi", [
        "Frozen exact-source and candidate preflight",
        "Restore exact qualified BH closure",
        "Compile and freshly kernel replay actual core consumer",
        "Preserve exact actual core proof and closure"])
    p = download(e, BI_RUN, BI_ART, BI_SIZE, BI_HASH, f"bfss-fixed52-bi-actual-core-binding-{BI}-1")
    union = {}
    with safe_zip(p) as z:
        assert z.read("tested-sha.txt").decode().strip() == BI
        for name in ("environment-sha256.txt", "mathlib-pins.log"):
            assert z.read(name) == (e/name).read_bytes()
        pins = z.read("bi-tested-blobs.txt").decode().splitlines()
        assert len(pins) == len(set(pins)) == 3
        for line in pins:
            _, path = line.split("\t")
            assert git("ls-tree", BI, "--", path) == line
            assert git("ls-tree", "HEAD", "--", path) == line
        assert z.read("bi-restoration.log").decode().strip().endswith(
            "BFSS_FIXED52_BI_BH_CLOSURE_RESTORED_GREEN")
        assert z.read("bi-qualification.log").decode().strip().endswith(
            "BFSS_FIXED52_BI_ACTUAL_CORE_STRICT_GREEN")
        final = json.loads(z.read("bi-final-hashes.json"))
        restored = json.loads(z.read("donor-bh-final-hashes.json"))
        assert sum(k.endswith(".olean") for k in final) == 1226
        assert sum(k.endswith(".olean") for k in restored) == 1225
        assert all(final.get(k) == h for k, h in restored.items())
        mod = ROOT+"ActualCoreBinding"
        assert {k for k in final.keys()-restored.keys() if k.endswith(".olean")} == {
            BIN+mod.replace(".", "/")+".olean"}
        assert all(re.fullmatch(r"[0-9a-f]{64}", h) for h in final.values())
        receipt = json.loads(z.read("bi-restoration.json"))
        assert receipt["modules"] == 1225 and receipt["run"] == 49979951873
        assert receipt["artifact"] == 17084076748 and receipt["sourcePins"] == 3
        assert receipt["sha256"] == "2aee707a62dc9eecf6321e5cc8fea0f43453b0889dd9acf8e814563f75f22c74"
        name = "sources/lean/"+mod.replace(".", "/")+".lean"
        assert z.read(name) == TEMPLATE.with_name("BFSSFixed52ActualCoreBinding.lean").read_bytes()
        roots_text(z.read(mod+".compile.log").decode(),
            ["FCP.BFSSFixed52ActualCoreBinding."+r for r in
             ("familyOperator_map","scalar_invariants_of_color_rotation","actualColor_column",
              "actualColor_row","actualColor_coordinates","actualColor_scalar_invariants",
              "family_forward","originalRealK_forward","originalCore_actualGauge_forward",
              "originalSeedCore_actualGauge_forward")])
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
        for name in ("bi-final-hashes.json","bi-restoration.json","bi-qualification.log",
                     "bi-restoration.log","donor-bh-restoration.json","donor-bh-final-hashes.json"):
            (e/("donor-"+name)).write_bytes(z.read(name))
    p.unlink()
    (e/"bj-restoration.json").write_text(json.dumps({
        "run":BI_RUN,"job":BI_JOB,"artifact":BI_ART,"candidate":BI,
        "sha256":BI_HASH,"modules":1226,"sourcePins":3},indent=2)+"\n")
    print("BFSS_FIXED52_BJ_BI_CLOSURE_RESTORED_GREEN", flush=True)

def qualify(e):
    s = TEMPLATE.read_text()
    assert re.findall(r"(?m)^import (\S+)$",s) == [
        ROOT+"ActualCoreBinding",
        PREFIX+"BFSSFixed52GaussianProfile"]
    assert re.findall(r"(?m)^#print axioms (\S+)$",s) == ROOTS
    assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s)
    assert "set_option autoImplicit false" in s and "set_option warningAsError true" in s
    assert (e/"bj-restoration.json").exists()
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
    union = json.loads((e/"donor-bi-final-hashes.json").read_text())
    for suff in ("",".private",".server"):
        f = Path(str(dst)+suff)
        if f.exists():
            key = str(f.relative_to("lean"))
            restore = e/"compiled"/key
            assert key not in union and not restore.exists()
            restore.parent.mkdir(parents=True,exist_ok=True)
            restore.write_bytes(f.read_bytes())
            union[key] = digest(f)
    assert sum(k.endswith(".olean") for k in union) == 1227
    for k,v in union.items():
        assert digest(Path("lean")/k) == digest(e/"compiled"/k) == v
    subprocess.run(["git","diff","--exit-code","HEAD","--","lean"],check=True)
    (e/"bj-final-hashes.json").write_text(json.dumps(union,indent=2)+"\n")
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
