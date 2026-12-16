"""FIXED52-BE: consume exact BD closure; normalize seed and bind literal K."""
import json
from pathlib import Path
import re
import subprocess
import sys

from qualify_fixed52_exchange_global import (
    BIN, ROOT, exact_job, download, safe_zip, roots_text, source, restore_binary,
)
from qualify_fixed52_exchange_shards import digest, run, check_roots

BD = "5b2a9dc7af623b1f94c5ab15323cbbc06405ac05"
BD_RUN = 49746836518
BD_JOB = 153248399609
BD_ART = 16977356546
BD_SIZE = 253364298
BD_HASH = "e962d2ed7dd5332a7915568a2d383017e94d6ee1acbb9b2105a0bbd348e43bbd"
PREFIX = "OAI.MathematicalPhysics.BFSS.Contrib.Kotler."
MOD = ROOT + "SeedKBinding"
NAMESPACE = "FCP.BFSSFixed52SeedKBinding."
ROOTS = ["originalSeed_eq_scaled_frozen", "originalSeed_actualGauge_fixed",
         "spinPair_reverse", "originalTrialK_eq_twice_spinPair", "originalTrialK_signed",
         "originalTrialK_actualGauge_forward"]
TEMPLATE = Path(__file__).resolve().with_name("BFSSFixed52SeedKBinding.lean")
SENTINEL = "BFSS_FIXED52_BE_SEED_K_STRICT_GREEN"

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def restore(e):
    exact_job(BD_RUN, 1, BD_JOB, BD, "fixed52bd", [
        "Frozen exact-source and candidate preflight",
        "Restore exact qualified BC closure",
        "Compile and freshly kernel replay gauge fixedness consumer",
        "Preserve exact gauge proof and closure"])
    p = download(e, BD_RUN, BD_ART, BD_SIZE, BD_HASH, f"bfss-fixed52-bd-gauge-{BD}-1")
    union = {}
    with safe_zip(p) as z:
        assert z.read("tested-sha.txt").decode().strip() == BD
        for name in ("environment-sha256.txt", "mathlib-pins.log"):
            assert z.read(name) == (e/name).read_bytes()
        pins = z.read("bd-tested-blobs.txt").decode().splitlines()
        assert len(pins) == len(set(pins)) == 3
        for line in pins:
            _, path = line.split("\t")
            assert git("ls-tree", BD, "--", path) == line
            assert git("ls-tree", "HEAD", "--", path) == line
        assert z.read("bd-restoration.log").decode().strip().endswith(
            "BFSS_FIXED52_BD_BC_CLOSURE_RESTORED_GREEN")
        assert z.read("bd-qualification.log").decode().strip().endswith(
            "BFSS_FIXED52_BD_FERMION_SU2_FIXED_STRICT_GREEN")
        final = json.loads(z.read("bd-final-hashes.json"))
        restored = json.loads(z.read("donor-bc-final-hashes.json"))
        assert sum(k.endswith(".olean") for k in final) == 1221
        assert sum(k.endswith(".olean") for k in restored) == 1220
        assert all(final.get(k) == h for k, h in restored.items())
        mod = ROOT+"GaugeBinding"
        assert {k for k in final.keys()-restored.keys() if k.endswith(".olean")} == {
            BIN+mod.replace(".", "/")+".olean"}
        assert all(re.fullmatch(r"[0-9a-f]{64}", h) for h in final.values())
        receipt = json.loads(z.read("bd-restoration.json"))
        assert receipt["modules"] == 1220 and receipt["run"] == 49668732076
        assert receipt["artifact"] == 16941392999 and receipt["sourcePins"] == 3
        assert receipt["sha256"] == "9ef8c30c6cc07c71503109756dba38a2f73e3355c1301c64cc60bdfdc6240ec5"
        name = "sources/lean/"+mod.replace(".", "/")+".lean"
        assert z.read(name) == TEMPLATE.with_name("BFSSFixed52GaugeBinding.lean").read_bytes()
        roots_text(z.read(mod+".compile.log").decode(),
            ["FCP.BFSSFixed52GaugeBinding."+r for r in
             ("generator_zero_implies_fiber_flow_fixed","frozenFiber_two_flows_fixed",
              "frozenFiber_gauge_fixed","frozenFiber_actualGauge_fixed",
              "frozenFiber_nonzero_actualGauge_fixed")])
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
        for name in ("bd-final-hashes.json","bd-restoration.json","bd-qualification.log",
                     "bd-restoration.log","donor-bc-restoration.json","donor-bc-final-hashes.json"):
            (e/("donor-"+name)).write_bytes(z.read(name))
    p.unlink()
    (e/"be-restoration.json").write_text(json.dumps({
        "run":BD_RUN,"job":BD_JOB,"artifact":BD_ART,"candidate":BD,
        "sha256":BD_HASH,"modules":1221,"sourcePins":3},indent=2)+"\n")
    print("BFSS_FIXED52_BE_BD_CLOSURE_RESTORED_GREEN", flush=True)

def qualify(e):
    s = TEMPLATE.read_text()
    assert re.findall(r"(?m)^import (\S+)$",s) == [
        ROOT+"GaugeBinding",
        "diagnostics.BFSSFixed52PackedSeedAudit",
        PREFIX+"BFSSFixed52PolynomialCores",
        PREFIX+"HPCARTL0B3BR2OriginalSignedWitnessCovariance"]
    assert re.findall(r"(?m)^#print axioms (\S+)$",s) == ROOTS
    assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s)
    assert "set_option autoImplicit false" in s and "set_option warningAsError true" in s
    assert (e/"be-restoration.json").exists()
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
    union = json.loads((e/"donor-bd-final-hashes.json").read_text())
    for suff in ("",".private",".server"):
        f = Path(str(dst)+suff)
        if f.exists():
            key = str(f.relative_to("lean"))
            restore = e/"compiled"/key
            assert key not in union and not restore.exists()
            restore.parent.mkdir(parents=True,exist_ok=True)
            restore.write_bytes(f.read_bytes())
            union[key] = digest(f)
    assert sum(k.endswith(".olean") for k in union) == 1222
    for k,v in union.items():
        assert digest(Path("lean")/k) == digest(e/"compiled"/k) == v
    subprocess.run(["git","diff","--exit-code","HEAD","--","lean"],check=True)
    (e/"be-final-hashes.json").write_text(json.dumps(union,indent=2)+"\n")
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
