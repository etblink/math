"""FIXED52-BT: exact BS closure and literal regulated energy integrals."""
import json
from pathlib import Path
import re
import subprocess
import sys

from qualify_fixed52_exchange_global import (
    BIN, ROOT, exact_job, download, safe_zip, roots_text, source, restore_binary,
)
from qualify_fixed52_exchange_shards import digest, run, check_roots

BS = "e3b1781a7f7d5e0770dd11e0fd90e398de53c33e"
BS_RUN = 50374232342
BS_JOB = 155408836517
BS_ART = 17264834809
BS_SIZE = 255971318
BS_HASH = "5a76ccd9c846e552793f214164395690529601042ebad2ead015efb6b9e7644e"
PREFIX = "OAI.MathematicalPhysics.BFSS.Contrib.Kotler."
MOD = ROOT + "WeightedIntegral"
NAMESPACE = "FCP.BFSSFixed52WeightedIntegral."
ROOTS = ["hilbert_sq_integral","weightedChargeField_norm_sq","charge_sq_integrable","radial_charge_sq_integrable","weightedChargeL2_sq_integral_split","literalMass_eq","literalMass_pos","ordinaryChargeL2_sq_integral","normalized_native_energy_integral","normalized_weighted_energy_quotient","normalized_weighted_energy_integral","fixed52_quarter_energy_iff"]
TEMPLATE = Path(__file__).resolve().with_name("BFSSFixed52WeightedIntegral.lean")
SENTINEL = "BFSS_FIXED52_BT_WEIGHTED_INTEGRAL_STRICT_GREEN"

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def restore(e):
    exact_job(BS_RUN, 1, BS_JOB, BS, "fixed52bs", [
        "Frozen exact-source and candidate preflight",
        "Restore exact qualified BR closure",
        "Compile and freshly kernel replay weighted trial consumer",
        "Preserve exact weighted trial proof and closure"])
    p = download(e, BS_RUN, BS_ART, BS_SIZE, BS_HASH, f"bfss-fixed52-bs-weighted-trial-{BS}-1")
    union = {}
    with safe_zip(p) as z:
        assert z.read("tested-sha.txt").decode().strip() == BS
        for name in ("environment-sha256.txt", "mathlib-pins.log"):
            assert z.read(name) == (e/name).read_bytes()
        pins = z.read("bs-tested-blobs.txt").decode().splitlines()
        assert len(pins) == len(set(pins)) == 3
        for line in pins:
            _, path = line.split("\t")
            assert git("ls-tree", BS, "--", path) == line
            assert git("ls-tree", "HEAD", "--", path) == line
        assert z.read("bs-restoration.log").decode().strip().endswith(
            "BFSS_FIXED52_BS_BR_CLOSURE_RESTORED_GREEN")
        assert z.read("bs-qualification.log").decode().strip().endswith(
            "BFSS_FIXED52_BS_WEIGHTED_TRIAL_STRICT_GREEN")
        final = json.loads(z.read("bs-final-hashes.json"))
        restored = json.loads(z.read("donor-br-final-hashes.json"))
        assert sum(k.endswith(".olean") for k in final) == 1241
        assert sum(k.endswith(".olean") for k in restored) == 1240
        assert all(final.get(k) == h for k, h in restored.items())
        mod = ROOT+"WeightedTrial"
        assert {k for k in final.keys()-restored.keys() if k.endswith(".olean")} == {
            BIN+mod.replace(".", "/")+".olean"}
        assert all(re.fullmatch(r"[0-9a-f]{64}", h) for h in final.values())
        receipt = json.loads(z.read("bs-restoration.json"))
        assert receipt["modules"] == 1240 and receipt["run"] == 50346457008 and receipt["attempt"] == 1
        assert receipt["artifact"] == 17253456710 and receipt["sourcePins"] == 3
        assert receipt["sha256"] == "3b55d7cabe744bb217c2680b0c2d13bb522801ce6ab514e5e6104563db3125a2"
        name = "sources/lean/"+mod.replace(".", "/")+".lean"
        assert z.read(name) == TEMPLATE.with_name("BFSSFixed52WeightedTrial.lean").read_bytes()
        roots_text(z.read(mod+".compile.log").decode(),
            ["FCP.BFSSFixed52WeightedTrial."+r for r in ["literalSection_envelope","originalGaussianTrial_envelope","originalGaussianTrial_fderiv_envelope","kineticField_envelope","potentialField_envelope","originalGaussianTrial_charge_envelope","originalRadialWeight_envelope","weightedChargeField_memLp","weightedChargeL2_reciprocal","normalizedWeightedOutput_reciprocal","normalized_weighted_graph","normalized_weighted_domain"]])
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
        for name in ("bs-final-hashes.json","bs-restoration.json","bs-qualification.log",
                     "bs-restoration.log","donor-br-restoration.json","donor-br-final-hashes.json"):
            (e/("donor-"+name)).write_bytes(z.read(name))
    p.unlink()
    (e/"bt-restoration.json").write_text(json.dumps({
        "run":BS_RUN,"attempt":1,"job":BS_JOB,"artifact":BS_ART,"candidate":BS,
        "sha256":BS_HASH,"modules":1241,"sourcePins":3},indent=2)+"\n")
    print("BFSS_FIXED52_BT_BS_CLOSURE_RESTORED_GREEN", flush=True)

def qualify(e):
    s = TEMPLATE.read_text()
    assert re.findall(r"(?m)^import (\S+)$",s) == [ROOT+"WeightedTrial"]
    assert re.findall(r"(?m)^#print axioms (\S+)$",s) == ROOTS
    assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s)
    assert "set_option autoImplicit false" in s and "set_option warningAsError true" in s
    assert (e/"bt-restoration.json").exists()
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
    union = json.loads((e/"donor-bs-final-hashes.json").read_text())
    for suff in ("",".private",".server"):
        f = Path(str(dst)+suff)
        if f.exists():
            key = str(f.relative_to("lean"))
            restore = e/"compiled"/key
            assert key not in union and not restore.exists()
            restore.parent.mkdir(parents=True,exist_ok=True)
            restore.write_bytes(f.read_bytes())
            union[key] = digest(f)
    assert sum(k.endswith(".olean") for k in union) == 1242
    for k,v in union.items():
        assert digest(Path("lean")/k) == digest(e/"compiled"/k) == v
    subprocess.run(["git","diff","--exit-code","HEAD","--","lean"],check=True)
    (e/"bt-final-hashes.json").write_text(json.dumps(union,indent=2)+"\n")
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
