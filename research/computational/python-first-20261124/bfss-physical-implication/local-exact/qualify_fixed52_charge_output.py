"""FIXED52-BP: exact BO closure and original charge output L2."""
import json
from pathlib import Path
import re
import subprocess
import sys

from qualify_fixed52_exchange_global import (
    BIN, ROOT, exact_job, download, safe_zip, roots_text, source, restore_binary,
)
from qualify_fixed52_exchange_shards import digest, run, check_roots

BO = "c91ed2b562493067694debdaa708992b700637d2"
BO_RUN = 50181268726
BO_JOB = 154754501529
BO_ART = 17178789618
BO_SIZE = 255189902
BO_HASH = "ad4533bd9c3c080b5947b9ac8953a2f812a201bcc05cb641f42edc6c1638042d"
PREFIX = "OAI.MathematicalPhysics.BFSS.Contrib.Kotler."
MOD = ROOT + "ChargeOutput"
NAMESPACE = "FCP.BFSSFixed52ChargeOutput."
ROOTS = ["kineticField_core_apply","ordinaryChargeField_core_apply","derivative_direction_memLp","kineticField_memLp","potentialOperator_smul","potentialOperator_global_bound","potentialField_weighted_memLp","ordinaryChargeField_memLp","originalGaussianTrial_charge_memLp","originalGaussianTrialChargeL2_ae"]
TEMPLATE = Path(__file__).resolve().with_name("BFSSFixed52ChargeOutput.lean")
SENTINEL = "BFSS_FIXED52_BP_CHARGE_OUTPUT_STRICT_GREEN"

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def restore(e):
    exact_job(BO_RUN, 1, BO_JOB, BO, "fixed52bo", [
        "Frozen exact-source and candidate preflight",
        "Restore exact qualified BN closure",
        "Compile and freshly kernel replay trial integrability consumer",
        "Preserve exact trial integrability proof and closure"])
    p = download(e, BO_RUN, BO_ART, BO_SIZE, BO_HASH, f"bfss-fixed52-bo-trial-integrability-{BO}-1")
    union = {}
    with safe_zip(p) as z:
        assert z.read("tested-sha.txt").decode().strip() == BO
        for name in ("environment-sha256.txt", "mathlib-pins.log"):
            assert z.read(name) == (e/name).read_bytes()
        pins = z.read("bo-tested-blobs.txt").decode().splitlines()
        assert len(pins) == len(set(pins)) == 3
        for line in pins:
            _, path = line.split("\t")
            assert git("ls-tree", BO, "--", path) == line
            assert git("ls-tree", "HEAD", "--", path) == line
        assert z.read("bo-restoration.log").decode().strip().endswith(
            "BFSS_FIXED52_BO_BN_CLOSURE_RESTORED_GREEN")
        assert z.read("bo-qualification.log").decode().strip().endswith(
            "BFSS_FIXED52_BO_TRIAL_INTEGRABILITY_STRICT_GREEN")
        final = json.loads(z.read("bo-final-hashes.json"))
        restored = json.loads(z.read("donor-bn-final-hashes.json"))
        assert sum(k.endswith(".olean") for k in final) == 1237
        assert sum(k.endswith(".olean") for k in restored) == 1236
        assert all(final.get(k) == h for k, h in restored.items())
        mod = ROOT+"TrialIntegrability"
        assert {k for k in final.keys()-restored.keys() if k.endswith(".olean")} == {
            BIN+mod.replace(".", "/")+".olean"}
        assert all(re.fullmatch(r"[0-9a-f]{64}", h) for h in final.values())
        receipt = json.loads(z.read("bo-restoration.json"))
        assert receipt["modules"] == 1236 and receipt["run"] == 50141147348
        assert receipt["artifact"] == 17161105432 and receipt["sourcePins"] == 3
        assert receipt["sha256"] == "df8c9284ceb65cc3feaf3184c3575b6474e55bfc70a3071485ecb6fcbef594d9"
        name = "sources/lean/"+mod.replace(".", "/")+".lean"
        assert z.read(name) == TEMPLATE.with_name("BFSSFixed52TrialIntegrability.lean").read_bytes()
        roots_text(z.read(mod+".compile.log").decode(),
            ["FCP.BFSSFixed52TrialIntegrability."+r for r in ["shifted_power_bound","memLp_of_gaussian_envelope","product_fderiv_norm_le","literalSection_fderiv_bound","literalSection_fderiv_memLp","literalSection_quadratic_memLp","originalGaussianTrial_fderiv_memLp","originalGaussianTrial_quadratic_memLp"]])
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
        for name in ("bo-final-hashes.json","bo-restoration.json","bo-qualification.log",
                     "bo-restoration.log","donor-bn-restoration.json","donor-bn-final-hashes.json"):
            (e/("donor-"+name)).write_bytes(z.read(name))
    p.unlink()
    (e/"bp-restoration.json").write_text(json.dumps({
        "run":BO_RUN,"job":BO_JOB,"artifact":BO_ART,"candidate":BO,
        "sha256":BO_HASH,"modules":1237,"sourcePins":3},indent=2)+"\n")
    print("BFSS_FIXED52_BP_BO_CLOSURE_RESTORED_GREEN", flush=True)

def qualify(e):
    s = TEMPLATE.read_text()
    assert re.findall(r"(?m)^import (\S+)$",s) == [ROOT+"TrialIntegrability"]
    assert re.findall(r"(?m)^#print axioms (\S+)$",s) == ROOTS
    assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s)
    assert "set_option autoImplicit false" in s and "set_option warningAsError true" in s
    assert (e/"bp-restoration.json").exists()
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
    union = json.loads((e/"donor-bo-final-hashes.json").read_text())
    for suff in ("",".private",".server"):
        f = Path(str(dst)+suff)
        if f.exists():
            key = str(f.relative_to("lean"))
            restore = e/"compiled"/key
            assert key not in union and not restore.exists()
            restore.parent.mkdir(parents=True,exist_ok=True)
            restore.write_bytes(f.read_bytes())
            union[key] = digest(f)
    assert sum(k.endswith(".olean") for k in union) == 1238
    for k,v in union.items():
        assert digest(Path("lean")/k) == digest(e/"compiled"/k) == v
    subprocess.run(["git","diff","--exit-code","HEAD","--","lean"],check=True)
    (e/"bp-final-hashes.json").write_text(json.dumps(union,indent=2)+"\n")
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
