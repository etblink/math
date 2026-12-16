"""FIXED52-BD: consume exact BC closure and prove actual fermionic SU2 fixedness."""
import json
from pathlib import Path
import re
import subprocess
import sys

from qualify_fixed52_exchange_global import (
    BIN, ROOT, exact_job, download, safe_zip, roots_text, source, restore_binary,
)
from qualify_fixed52_exchange_shards import digest, run, check_roots

BC = "ff49db48ddc432ffb7b76629e5ed46f63f4421ca"
BC_RUN = 49668732076
BC_JOB = 152986823402
BC_ART = 16941392999
BC_SIZE = 253375361
BC_HASH = "9ef8c30c6cc07c71503109756dba38a2f73e3355c1301c64cc60bdfdc6240ec5"
PREFIX = "OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies."
MOD = ROOT + "GaugeBinding"
NAMESPACE = "FCP.BFSSFixed52GaugeBinding."
ROOTS = ["generator_zero_implies_fiber_flow_fixed", "frozenFiber_two_flows_fixed",
         "frozenFiber_gauge_fixed", "frozenFiber_actualGauge_fixed",
         "frozenFiber_nonzero_actualGauge_fixed"]
TEMPLATE = Path(__file__).resolve().with_name("BFSSFixed52GaugeBinding.lean")
SENTINEL = "BFSS_FIXED52_BD_FERMION_SU2_FIXED_STRICT_GREEN"

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def restore(e):
    exact_job(BC_RUN, 1, BC_JOB, BC, "fixed52bc", [
        "Frozen exact-source and candidate preflight",
        "Restore exact qualified BB closure",
        "Compile and freshly kernel replay native consumer",
        "Preserve exact native proof and closure"])
    p = download(e, BC_RUN, BC_ART, BC_SIZE, BC_HASH, f"bfss-fixed52-bc-native-{BC}-1")
    union = {}
    with safe_zip(p) as z:
        assert z.read("tested-sha.txt").decode().strip() == BC
        for name in ("environment-sha256.txt", "mathlib-pins.log"):
            assert z.read(name) == (e/name).read_bytes()
        pins = z.read("bc-tested-blobs.txt").decode().splitlines()
        assert len(pins) == len(set(pins)) == 3
        for line in pins:
            _, path = line.split("\t")
            assert git("ls-tree", BC, "--", path) == line
            assert git("ls-tree", "HEAD", "--", path) == line
        assert z.read("bc-restoration.log").decode().strip().endswith(
            "BFSS_FIXED52_BC_BB_CLOSURE_RESTORED_GREEN")
        assert z.read("bc-qualification.log").decode().strip().endswith(
            "BFSS_FIXED52_BC_NATIVE_TWO_GENERATORS_STRICT_GREEN")
        final = json.loads(z.read("bc-final-hashes.json"))
        restored = json.loads(z.read("donor-bb-final-hashes.json"))
        assert sum(k.endswith(".olean") for k in final) == 1220
        assert sum(k.endswith(".olean") for k in restored) == 1219
        assert all(final.get(k) == h for k, h in restored.items())
        mod = ROOT+"NativeBinding"
        assert {k for k in final.keys()-restored.keys() if k.endswith(".olean")} == {
            BIN+mod.replace(".", "/")+".olean"}
        assert all(re.fullmatch(r"[0-9a-f]{64}", h) for h in final.values())
        receipt = json.loads(z.read("bc-restoration.json"))
        assert receipt["modules"] == 1219 and receipt["run"] == 49663197362
        assert receipt["artifact"] == 16937887790 and receipt["sourcePins"] == 58
        assert receipt["sha256"] == "386012f2c19eccf7abf3c9718af9b936f267e6ba198f8bfb91790270ad216734"
        name = "sources/lean/"+mod.replace(".", "/")+".lean"
        assert z.read(name) == TEMPLATE.with_name("BFSSFixed52NativeBinding.lean").read_bytes()
        roots_text(z.read(mod+".compile.log").decode(),
            ["FCP.BFSSFixed52NativeBinding."+r for r in
             ("frozenPacked_nonzero","frozenFiber_nonzero","frozenFiber_two_generators_zero",
              "frozenFiber_nonzero_two_generators")])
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
        for name in ("bc-final-hashes.json","bc-restoration.json","bc-qualification.log",
                     "bc-restoration.log","donor-bb-ba-receipts.json","donor-bb-ax-receipt.json"):
            (e/("donor-"+name)).write_bytes(z.read(name))
    p.unlink()
    (e/"bd-restoration.json").write_text(json.dumps({
        "run":BC_RUN,"job":BC_JOB,"artifact":BC_ART,"candidate":BC,
        "sha256":BC_HASH,"modules":1220,"sourcePins":3},indent=2)+"\n")
    print("BFSS_FIXED52_BD_BC_CLOSURE_RESTORED_GREEN", flush=True)

def qualify(e):
    s = TEMPLATE.read_text()
    assert re.findall(r"(?m)^import (\S+)$",s) == [
        ROOT+"NativeBinding",
        PREFIX+"SU2BFSSPhysicalDomainL6G7KOriginalSourceFlowExactGaugeImplementationProbe",
        PREFIX+"SU2BFSSPhysicalDomainL6H5E8YOriginalSU2ExactSourceEulerFactorizationProbe",
        PREFIX+"SU2BFSSG4JExactGaugeDataAssemblyProbe"]
    assert re.findall(r"(?m)^#print axioms (\S+)$",s) == ROOTS
    assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s)
    assert "set_option autoImplicit false" in s and "set_option warningAsError true" in s
    assert (e/"bd-restoration.json").exists()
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
    union = json.loads((e/"donor-bc-final-hashes.json").read_text())
    for suff in ("",".private",".server"):
        f = Path(str(dst)+suff)
        if f.exists():
            key = str(f.relative_to("lean"))
            restore = e/"compiled"/key
            assert key not in union and not restore.exists()
            restore.parent.mkdir(parents=True,exist_ok=True)
            restore.write_bytes(f.read_bytes())
            union[key] = digest(f)
    assert sum(k.endswith(".olean") for k in union) == 1221
    for k,v in union.items():
        assert digest(Path("lean")/k) == digest(e/"compiled"/k) == v
    subprocess.run(["git","diff","--exit-code","HEAD","--","lean"],check=True)
    (e/"bd-final-hashes.json").write_text(json.dumps(union,indent=2)+"\n")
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
