"""FIXED52-BQ: exact BP closure and native physical common-domain witness."""
import json
from pathlib import Path
import re
import subprocess
import sys

from qualify_fixed52_exchange_global import (
    BIN, ROOT, exact_job, download, safe_zip, roots_text, source, restore_binary,
)
from qualify_fixed52_exchange_shards import digest, run, check_roots

BP = "764a23074d4244eb1eb8d9d3c9900ef2eb6bb8a2"
BP_RUN = 50265481162
BP_JOB = 155034343014
BP_ART = 17214322568
BP_SIZE = 255382604
BP_HASH = "b1e2e7293a529bd5ef35a385a19738aae660983104806688351c603843e3682e"
PREFIX = "OAI.MathematicalPhysics.BFSS.Contrib.Kotler."
MOD = ROOT + "WeakPairing"
NAMESPACE = "FCP.BFSSFixed52WeakPairing."
ROOTS = ["kineticTerm_pairing","kineticField_pairing","ordinaryChargeField_weak_pair","originalGaussianTrial_weak_pair","original_fixed52_hilbert_weak_pair","normalized_fixed52_hilbert_weak_pair","original_fixed52_native_domain","normalized_fixed52_native_domain","normalized_fixed52_native_unit"]
TEMPLATE = Path(__file__).resolve().with_name("BFSSFixed52WeakPairing.lean")
SENTINEL = "BFSS_FIXED52_BQ_WEAK_PAIRING_STRICT_GREEN"

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def restore(e):
    exact_job(BP_RUN, 1, BP_JOB, BP, "fixed52bp", [
        "Frozen exact-source and candidate preflight",
        "Restore exact qualified BO closure",
        "Compile and freshly kernel replay charge output consumer",
        "Preserve exact charge output proof and closure"])
    p = download(e, BP_RUN, BP_ART, BP_SIZE, BP_HASH, f"bfss-fixed52-bp-charge-output-{BP}-1")
    union = {}
    with safe_zip(p) as z:
        assert z.read("tested-sha.txt").decode().strip() == BP
        for name in ("environment-sha256.txt", "mathlib-pins.log"):
            assert z.read(name) == (e/name).read_bytes()
        pins = z.read("bp-tested-blobs.txt").decode().splitlines()
        assert len(pins) == len(set(pins)) == 3
        for line in pins:
            _, path = line.split("\t")
            assert git("ls-tree", BP, "--", path) == line
            assert git("ls-tree", "HEAD", "--", path) == line
        assert z.read("bp-restoration.log").decode().strip().endswith(
            "BFSS_FIXED52_BP_BO_CLOSURE_RESTORED_GREEN")
        assert z.read("bp-qualification.log").decode().strip().endswith(
            "BFSS_FIXED52_BP_CHARGE_OUTPUT_STRICT_GREEN")
        final = json.loads(z.read("bp-final-hashes.json"))
        restored = json.loads(z.read("donor-bo-final-hashes.json"))
        assert sum(k.endswith(".olean") for k in final) == 1238
        assert sum(k.endswith(".olean") for k in restored) == 1237
        assert all(final.get(k) == h for k, h in restored.items())
        mod = ROOT+"ChargeOutput"
        assert {k for k in final.keys()-restored.keys() if k.endswith(".olean")} == {
            BIN+mod.replace(".", "/")+".olean"}
        assert all(re.fullmatch(r"[0-9a-f]{64}", h) for h in final.values())
        receipt = json.loads(z.read("bp-restoration.json"))
        assert receipt["modules"] == 1237 and receipt["run"] == 50181268726
        assert receipt["artifact"] == 17178789618 and receipt["sourcePins"] == 3
        assert receipt["sha256"] == "ad4533bd9c3c080b5947b9ac8953a2f812a201bcc05cb641f42edc6c1638042d"
        name = "sources/lean/"+mod.replace(".", "/")+".lean"
        assert z.read(name) == TEMPLATE.with_name("BFSSFixed52ChargeOutput.lean").read_bytes()
        roots_text(z.read(mod+".compile.log").decode(),
            ["FCP.BFSSFixed52ChargeOutput."+r for r in ["kineticField_core_apply","ordinaryChargeField_core_apply","derivative_direction_memLp","kineticField_memLp","potentialOperator_smul","potentialOperator_global_bound","potentialField_weighted_memLp","ordinaryChargeField_memLp","originalGaussianTrial_charge_memLp","originalGaussianTrialChargeL2_ae"]])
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
        for name in ("bp-final-hashes.json","bp-restoration.json","bp-qualification.log",
                     "bp-restoration.log","donor-bo-restoration.json","donor-bo-final-hashes.json"):
            (e/("donor-"+name)).write_bytes(z.read(name))
    p.unlink()
    (e/"bq-restoration.json").write_text(json.dumps({
        "run":BP_RUN,"job":BP_JOB,"artifact":BP_ART,"candidate":BP,
        "sha256":BP_HASH,"modules":1238,"sourcePins":3},indent=2)+"\n")
    print("BFSS_FIXED52_BQ_BP_CLOSURE_RESTORED_GREEN", flush=True)

def qualify(e):
    s = TEMPLATE.read_text()
    assert re.findall(r"(?m)^import (\S+)$",s) == [ROOT+"ChargeOutput"]
    assert re.findall(r"(?m)^#print axioms (\S+)$",s) == ROOTS
    assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s)
    assert "set_option autoImplicit false" in s and "set_option warningAsError true" in s
    assert (e/"bq-restoration.json").exists()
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
    union = json.loads((e/"donor-bp-final-hashes.json").read_text())
    for suff in ("",".private",".server"):
        f = Path(str(dst)+suff)
        if f.exists():
            key = str(f.relative_to("lean"))
            restore = e/"compiled"/key
            assert key not in union and not restore.exists()
            restore.parent.mkdir(parents=True,exist_ok=True)
            restore.write_bytes(f.read_bytes())
            union[key] = digest(f)
    assert sum(k.endswith(".olean") for k in union) == 1239
    for k,v in union.items():
        assert digest(Path("lean")/k) == digest(e/"compiled"/k) == v
    subprocess.run(["git","diff","--exit-code","HEAD","--","lean"],check=True)
    (e/"bq-final-hashes.json").write_text(json.dumps(union,indent=2)+"\n")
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
