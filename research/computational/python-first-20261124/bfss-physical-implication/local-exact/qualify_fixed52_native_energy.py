"""FIXED52-BR: exact BQ attempt 2 closure and native energy quotient."""
import json
from pathlib import Path
import re
import subprocess
import sys

from qualify_fixed52_exchange_global import (
    BIN, ROOT, exact_job, download, safe_zip, roots_text, source, restore_binary,
)
from qualify_fixed52_exchange_shards import digest, run, check_roots

BQ = "e1d2bc8b47be24d9f631156aedaacb3fe4200dc9"
BQ_RUN = 50324901736
BQ_JOB = 155273653254
BQ_ART = 17248700360
BQ_SIZE = 255598773
BQ_HASH = "39d299eab64f7373b8a526978fdfe83b37f9c7225105966098c963ec048590d1"
PREFIX = "OAI.MathematicalPhysics.BFSS.Contrib.Kotler."
MOD = ROOT + "NativeEnergy"
NAMESPACE = "FCP.BFSSFixed52NativeEnergy."
ROOTS = ["individual_graph_le_ambient","core_pairing_unique","individual_graph_weak_output_unique","native_column_point","native_component_weak_output","original_native_component","normalized_native_component","normalized_native_energy_sum","normalized_native_energy_quotient"]
TEMPLATE = Path(__file__).resolve().with_name("BFSSFixed52NativeEnergy.lean")
SENTINEL = "BFSS_FIXED52_BR_NATIVE_ENERGY_STRICT_GREEN"

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def restore(e):
    exact_job(BQ_RUN, 2, BQ_JOB, BQ, "fixed52bq", [
        "Frozen exact-source and candidate preflight",
        "Restore exact qualified BP closure",
        "Compile and freshly kernel replay weak pairing consumer",
        "Preserve exact weak pairing proof and closure"])
    p = download(e, BQ_RUN, BQ_ART, BQ_SIZE, BQ_HASH, f"bfss-fixed52-bq-weak-pairing-{BQ}-2")
    union = {}
    with safe_zip(p) as z:
        assert z.read("tested-sha.txt").decode().strip() == BQ
        for name in ("environment-sha256.txt", "mathlib-pins.log"):
            assert z.read(name) == (e/name).read_bytes()
        pins = z.read("bq-tested-blobs.txt").decode().splitlines()
        assert len(pins) == len(set(pins)) == 3
        for line in pins:
            _, path = line.split("\t")
            assert git("ls-tree", BQ, "--", path) == line
            assert git("ls-tree", "HEAD", "--", path) == line
        assert z.read("bq-restoration.log").decode().strip().endswith(
            "BFSS_FIXED52_BQ_BP_CLOSURE_RESTORED_GREEN")
        assert z.read("bq-qualification.log").decode().strip().endswith(
            "BFSS_FIXED52_BQ_WEAK_PAIRING_STRICT_GREEN")
        final = json.loads(z.read("bq-final-hashes.json"))
        restored = json.loads(z.read("donor-bp-final-hashes.json"))
        assert sum(k.endswith(".olean") for k in final) == 1239
        assert sum(k.endswith(".olean") for k in restored) == 1238
        assert all(final.get(k) == h for k, h in restored.items())
        mod = ROOT+"WeakPairing"
        assert {k for k in final.keys()-restored.keys() if k.endswith(".olean")} == {
            BIN+mod.replace(".", "/")+".olean"}
        assert all(re.fullmatch(r"[0-9a-f]{64}", h) for h in final.values())
        receipt = json.loads(z.read("bq-restoration.json"))
        assert receipt["modules"] == 1238 and receipt["run"] == 50265481162
        assert receipt["artifact"] == 17214322568 and receipt["sourcePins"] == 3
        assert receipt["sha256"] == "b1e2e7293a529bd5ef35a385a19738aae660983104806688351c603843e3682e"
        name = "sources/lean/"+mod.replace(".", "/")+".lean"
        assert z.read(name) == TEMPLATE.with_name("BFSSFixed52WeakPairing.lean").read_bytes()
        roots_text(z.read(mod+".compile.log").decode(),
            ["FCP.BFSSFixed52WeakPairing."+r for r in ["kineticTerm_pairing","kineticField_pairing","ordinaryChargeField_weak_pair","originalGaussianTrial_weak_pair","original_fixed52_hilbert_weak_pair","normalized_fixed52_hilbert_weak_pair","original_fixed52_native_domain","normalized_fixed52_native_domain","normalized_fixed52_native_unit"]])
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
        for name in ("bq-final-hashes.json","bq-restoration.json","bq-qualification.log",
                     "bq-restoration.log","donor-bp-restoration.json","donor-bp-final-hashes.json"):
            (e/("donor-"+name)).write_bytes(z.read(name))
    p.unlink()
    (e/"br-restoration.json").write_text(json.dumps({
        "run":BQ_RUN,"attempt":2,"job":BQ_JOB,"artifact":BQ_ART,"candidate":BQ,
        "sha256":BQ_HASH,"modules":1239,"sourcePins":3},indent=2)+"\n")
    print("BFSS_FIXED52_BR_BQ_CLOSURE_RESTORED_GREEN", flush=True)

def qualify(e):
    s = TEMPLATE.read_text()
    assert re.findall(r"(?m)^import (\S+)$",s) == [ROOT+"WeakPairing"]
    assert re.findall(r"(?m)^#print axioms (\S+)$",s) == ROOTS
    assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s)
    assert "set_option autoImplicit false" in s and "set_option warningAsError true" in s
    assert (e/"br-restoration.json").exists()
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
    union = json.loads((e/"donor-bq-final-hashes.json").read_text())
    for suff in ("",".private",".server"):
        f = Path(str(dst)+suff)
        if f.exists():
            key = str(f.relative_to("lean"))
            restore = e/"compiled"/key
            assert key not in union and not restore.exists()
            restore.parent.mkdir(parents=True,exist_ok=True)
            restore.write_bytes(f.read_bytes())
            union[key] = digest(f)
    assert sum(k.endswith(".olean") for k in union) == 1240
    for k,v in union.items():
        assert digest(Path("lean")/k) == digest(e/"compiled"/k) == v
    subprocess.run(["git","diff","--exit-code","HEAD","--","lean"],check=True)
    (e/"br-final-hashes.json").write_text(json.dumps(union,indent=2)+"\n")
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
