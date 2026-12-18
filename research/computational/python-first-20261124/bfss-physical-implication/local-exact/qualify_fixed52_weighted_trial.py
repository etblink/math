"""FIXED52-BS: exact BR closure and regulated weighted charge graph."""
import json
from pathlib import Path
import re
import subprocess
import sys

from qualify_fixed52_exchange_global import (
    BIN, ROOT, exact_job, download, safe_zip, roots_text, source, restore_binary,
)
from qualify_fixed52_exchange_shards import digest, run, check_roots

BR = "c7917d0f2fb294f50197a13894c184511face773"
BR_RUN = 50346457008
BR_JOB = 155312231871
BR_ART = 17253456710
BR_SIZE = 255765516
BR_HASH = "3b55d7cabe744bb217c2680b0c2d13bb522801ce6ab514e5e6104563db3125a2"
PREFIX = "OAI.MathematicalPhysics.BFSS.Contrib.Kotler."
MOD = ROOT + "WeightedTrial"
NAMESPACE = "FCP.BFSSFixed52WeightedTrial."
ROOTS = ["literalSection_envelope","originalGaussianTrial_envelope","originalGaussianTrial_fderiv_envelope","kineticField_envelope","potentialField_envelope","originalGaussianTrial_charge_envelope","originalRadialWeight_envelope","weightedChargeField_memLp","weightedChargeL2_reciprocal","normalizedWeightedOutput_reciprocal","normalized_weighted_graph","normalized_weighted_domain"]
TEMPLATE = Path(__file__).resolve().with_name("BFSSFixed52WeightedTrial.lean")
SENTINEL = "BFSS_FIXED52_BS_WEIGHTED_TRIAL_STRICT_GREEN"

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def restore(e):
    exact_job(BR_RUN, 1, BR_JOB, BR, "fixed52br", [
        "Frozen exact-source and candidate preflight",
        "Restore exact qualified BQ closure",
        "Compile and freshly kernel replay native energy consumer",
        "Preserve exact native energy proof and closure"])
    p = download(e, BR_RUN, BR_ART, BR_SIZE, BR_HASH, f"bfss-fixed52-br-native-energy-{BR}-1")
    union = {}
    with safe_zip(p) as z:
        assert z.read("tested-sha.txt").decode().strip() == BR
        for name in ("environment-sha256.txt", "mathlib-pins.log"):
            assert z.read(name) == (e/name).read_bytes()
        pins = z.read("br-tested-blobs.txt").decode().splitlines()
        assert len(pins) == len(set(pins)) == 3
        for line in pins:
            _, path = line.split("\t")
            assert git("ls-tree", BR, "--", path) == line
            assert git("ls-tree", "HEAD", "--", path) == line
        assert z.read("br-restoration.log").decode().strip().endswith(
            "BFSS_FIXED52_BR_BQ_CLOSURE_RESTORED_GREEN")
        assert z.read("br-qualification.log").decode().strip().endswith(
            "BFSS_FIXED52_BR_NATIVE_ENERGY_STRICT_GREEN")
        final = json.loads(z.read("br-final-hashes.json"))
        restored = json.loads(z.read("donor-bq-final-hashes.json"))
        assert sum(k.endswith(".olean") for k in final) == 1240
        assert sum(k.endswith(".olean") for k in restored) == 1239
        assert all(final.get(k) == h for k, h in restored.items())
        mod = ROOT+"NativeEnergy"
        assert {k for k in final.keys()-restored.keys() if k.endswith(".olean")} == {
            BIN+mod.replace(".", "/")+".olean"}
        assert all(re.fullmatch(r"[0-9a-f]{64}", h) for h in final.values())
        receipt = json.loads(z.read("br-restoration.json"))
        assert receipt["modules"] == 1239 and receipt["run"] == 50324901736 and receipt["attempt"] == 2
        assert receipt["artifact"] == 17248700360 and receipt["sourcePins"] == 3
        assert receipt["sha256"] == "39d299eab64f7373b8a526978fdfe83b37f9c7225105966098c963ec048590d1"
        name = "sources/lean/"+mod.replace(".", "/")+".lean"
        assert z.read(name) == TEMPLATE.with_name("BFSSFixed52NativeEnergy.lean").read_bytes()
        roots_text(z.read(mod+".compile.log").decode(),
            ["FCP.BFSSFixed52NativeEnergy."+r for r in ["individual_graph_le_ambient","core_pairing_unique","individual_graph_weak_output_unique","native_column_point","native_component_weak_output","original_native_component","normalized_native_component","normalized_native_energy_sum","normalized_native_energy_quotient"]])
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
        for name in ("br-final-hashes.json","br-restoration.json","br-qualification.log",
                     "br-restoration.log","donor-bq-restoration.json","donor-bq-final-hashes.json"):
            (e/("donor-"+name)).write_bytes(z.read(name))
    p.unlink()
    (e/"bs-restoration.json").write_text(json.dumps({
        "run":BR_RUN,"attempt":1,"job":BR_JOB,"artifact":BR_ART,"candidate":BR,
        "sha256":BR_HASH,"modules":1240,"sourcePins":3},indent=2)+"\n")
    print("BFSS_FIXED52_BS_BR_CLOSURE_RESTORED_GREEN", flush=True)

def qualify(e):
    s = TEMPLATE.read_text()
    assert re.findall(r"(?m)^import (\S+)$",s) == [ROOT+"NativeEnergy", PREFIX+"P3AuxRADC3OriginalPhysicalWeightedChargeGraph",
        PREFIX+"P3AuxG0B0OriginalReciprocalFullL2AEMultiplication"]
    assert re.findall(r"(?m)^#print axioms (\S+)$",s) == ROOTS
    assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s)
    assert "set_option autoImplicit false" in s and "set_option warningAsError true" in s
    assert (e/"bs-restoration.json").exists()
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
    union = json.loads((e/"donor-br-final-hashes.json").read_text())
    for suff in ("",".private",".server"):
        f = Path(str(dst)+suff)
        if f.exists():
            key = str(f.relative_to("lean"))
            restore = e/"compiled"/key
            assert key not in union and not restore.exists()
            restore.parent.mkdir(parents=True,exist_ok=True)
            restore.write_bytes(f.read_bytes())
            union[key] = digest(f)
    assert sum(k.endswith(".olean") for k in union) == 1241
    for k,v in union.items():
        assert digest(Path("lean")/k) == digest(e/"compiled"/k) == v
    subprocess.run(["git","diff","--exit-code","HEAD","--","lean"],check=True)
    (e/"bs-final-hashes.json").write_text(json.dumps(union,indent=2)+"\n")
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
