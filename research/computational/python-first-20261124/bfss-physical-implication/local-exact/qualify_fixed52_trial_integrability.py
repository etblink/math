"""FIXED52-BO: exact BN closure and full trial derivative/weighted L2."""
import json
from pathlib import Path
import re
import subprocess
import sys

from qualify_fixed52_exchange_global import (
    BIN, ROOT, exact_job, download, safe_zip, roots_text, source, restore_binary,
)
from qualify_fixed52_exchange_shards import digest, run, check_roots

BN = "4d1da501af27c239885190ac5782ccfbe86855c1"
BN_RUN = 50141147348
BN_JOB = 154613620913
BN_ART = 17161105432
BN_SIZE = 254990185
BN_HASH = "df8c9284ceb65cc3feaf3184c3575b6474e55bfc70a3071485ecb6fcbef594d9"
PREFIX = "OAI.MathematicalPhysics.BFSS.Contrib.Kotler."
MOD = ROOT + "TrialIntegrability"
NAMESPACE = "FCP.BFSSFixed52TrialIntegrability."
ROOTS = ["shifted_power_bound","memLp_of_gaussian_envelope","product_fderiv_norm_le","literalSection_fderiv_bound","literalSection_fderiv_memLp","literalSection_quadratic_memLp","originalGaussianTrial_fderiv_memLp","originalGaussianTrial_quadratic_memLp"]
TEMPLATE = Path(__file__).resolve().with_name("BFSSFixed52TrialIntegrability.lean")
SENTINEL = "BFSS_FIXED52_BO_TRIAL_INTEGRABILITY_STRICT_GREEN"

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def restore(e):
    exact_job(BN_RUN, 1, BN_JOB, BN, "fixed52bn", [
        "Frozen exact-source and candidate preflight",
        "Restore exact qualified BM closure",
        "Compile and freshly kernel replay polynomial derivative consumer",
        "Preserve exact polynomial derivative proof and closure"])
    p = download(e, BN_RUN, BN_ART, BN_SIZE, BN_HASH, f"bfss-fixed52-bn-polynomial-derivative-{BN}-1")
    union = {}
    with safe_zip(p) as z:
        assert z.read("tested-sha.txt").decode().strip() == BN
        for name in ("environment-sha256.txt", "mathlib-pins.log"):
            assert z.read(name) == (e/name).read_bytes()
        pins = z.read("bn-tested-blobs.txt").decode().splitlines()
        assert len(pins) == len(set(pins)) == 3
        for line in pins:
            _, path = line.split("\t")
            assert git("ls-tree", BN, "--", path) == line
            assert git("ls-tree", "HEAD", "--", path) == line
        assert z.read("bn-restoration.log").decode().strip().endswith(
            "BFSS_FIXED52_BN_BM_CLOSURE_RESTORED_GREEN")
        assert z.read("bn-qualification.log").decode().strip().endswith(
            "BFSS_FIXED52_BN_POLYNOMIAL_DERIVATIVE_STRICT_GREEN")
        final = json.loads(z.read("bn-final-hashes.json"))
        restored = json.loads(z.read("donor-bm-final-hashes.json"))
        assert sum(k.endswith(".olean") for k in final) == 1236
        assert sum(k.endswith(".olean") for k in restored) == 1235
        assert all(final.get(k) == h for k, h in restored.items())
        mod = ROOT+"PolynomialDerivative"
        assert {k for k in final.keys()-restored.keys() if k.endswith(".olean")} == {
            BIN+mod.replace(".", "/")+".olean"}
        assert all(re.fullmatch(r"[0-9a-f]{64}", h) for h in final.values())
        receipt = json.loads(z.read("bn-restoration.json"))
        assert receipt["modules"] == 1235 and receipt["run"] == 50121810905
        assert receipt["artifact"] == 17151336733 and receipt["sourcePins"] == 3
        assert receipt["sha256"] == "1b2ed24283a6bcf220252c8dfda081d63bd25d125bacd3fafb26a569016b6f7f"
        name = "sources/lean/"+mod.replace(".", "/")+".lean"
        assert z.read(name) == TEMPLATE.with_name("BFSSFixed52PolynomialDerivative.lean").read_bytes()
        roots_text(z.read(mod+".compile.log").decode(),
            ["FCP.BFSSFixed52PolynomialDerivative."+r for r in ["invariantS_contDiff","invariantU_contDiff","familyOperator_contDiff","originalTrialCore_contDiff","originalRow_contDiff","homogeneous_fderiv_scaled","homogeneous_fderiv_bound","originalRow_fderiv_bound","literalSection_contDiff","originalGaussianTrial_contDiff_one"]])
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
        for name in ("bn-final-hashes.json","bn-restoration.json","bn-qualification.log",
                     "bn-restoration.log","donor-bm-restoration.json","donor-bm-final-hashes.json"):
            (e/("donor-"+name)).write_bytes(z.read(name))
    p.unlink()
    (e/"bo-restoration.json").write_text(json.dumps({
        "run":BN_RUN,"job":BN_JOB,"artifact":BN_ART,"candidate":BN,
        "sha256":BN_HASH,"modules":1236,"sourcePins":3},indent=2)+"\n")
    print("BFSS_FIXED52_BO_BN_CLOSURE_RESTORED_GREEN", flush=True)

def qualify(e):
    s = TEMPLATE.read_text()
    assert re.findall(r"(?m)^import (\S+)$",s) == [ROOT+"PolynomialDerivative"]
    assert re.findall(r"(?m)^#print axioms (\S+)$",s) == ROOTS
    assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s)
    assert "set_option autoImplicit false" in s and "set_option warningAsError true" in s
    assert (e/"bo-restoration.json").exists()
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
    union = json.loads((e/"donor-bn-final-hashes.json").read_text())
    for suff in ("",".private",".server"):
        f = Path(str(dst)+suff)
        if f.exists():
            key = str(f.relative_to("lean"))
            restore = e/"compiled"/key
            assert key not in union and not restore.exists()
            restore.parent.mkdir(parents=True,exist_ok=True)
            restore.write_bytes(f.read_bytes())
            union[key] = digest(f)
    assert sum(k.endswith(".olean") for k in union) == 1237
    for k,v in union.items():
        assert digest(Path("lean")/k) == digest(e/"compiled"/k) == v
    subprocess.run(["git","diff","--exit-code","HEAD","--","lean"],check=True)
    (e/"bo-final-hashes.json").write_text(json.dumps(union,indent=2)+"\n")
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
