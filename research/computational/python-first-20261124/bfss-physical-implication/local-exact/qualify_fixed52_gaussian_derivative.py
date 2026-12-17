"""FIXED52-BM: exact BL closure and literal Gaussian derivative decay."""
import json
from pathlib import Path
import re
import subprocess
import sys

from qualify_fixed52_exchange_global import (
    BIN, ROOT, exact_job, download, safe_zip, roots_text, source, restore_binary,
)
from qualify_fixed52_exchange_shards import digest, run, check_roots

BL = "adfa075481f01b7771eebfc4157be3386cd7e23d"
BL_RUN = 50036607985
BL_JOB = 154247763303
BL_ART = 17110184607
BL_SIZE = 254616775
BL_HASH = "980c69f7c94e27d8539872317d5ec6e5afab633ede6003a880afb87eae7da27b"
PREFIX = "OAI.MathematicalPhysics.BFSS.Contrib.Kotler."
MOD = ROOT + "GaussianDerivative"
NAMESPACE = "FCP.BFSSFixed52GaussianDerivative."
ROOTS = ["quadratic_hasFDerivAt","quadraticD_continuous","quadraticD_smul","quadraticD_linear_bound","gaussianIntegrand_hasFDerivAt","gaussianIntegrandD_continuous","gaussianIntegrandD_bound","gaussianProfile_hasFDerivAt","averagedD_continuous","gaussianProfile_contDiff_one","gaussianProfile_fderiv_bound"]
TEMPLATE = Path(__file__).resolve().with_name("BFSSFixed52GaussianDerivative.lean")
SENTINEL = "BFSS_FIXED52_BM_GAUSSIAN_DERIVATIVE_STRICT_GREEN"

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def restore(e):
    exact_job(BL_RUN, 1, BL_JOB, BL, "fixed52bl", [
        "Frozen exact-source and candidate preflight",
        "Restore exact qualified BK closure",
        "Compile and freshly kernel replay domain adapter consumer",
        "Preserve exact domain adapter proof and closure"])
    p = download(e, BL_RUN, BL_ART, BL_SIZE, BL_HASH, f"bfss-fixed52-bl-domain-adapter-{BL}-1")
    union = {}
    with safe_zip(p) as z:
        assert z.read("tested-sha.txt").decode().strip() == BL
        for name in ("environment-sha256.txt", "mathlib-pins.log"):
            assert z.read(name) == (e/name).read_bytes()
        pins = z.read("bl-tested-blobs.txt").decode().splitlines()
        assert len(pins) == len(set(pins)) == 3
        for line in pins:
            _, path = line.split("\t")
            assert git("ls-tree", BL, "--", path) == line
            assert git("ls-tree", "HEAD", "--", path) == line
        assert z.read("bl-restoration.log").decode().strip().endswith(
            "BFSS_FIXED52_BL_BK_CLOSURE_RESTORED_GREEN")
        assert z.read("bl-qualification.log").decode().strip().endswith(
            "BFSS_FIXED52_BL_DOMAIN_ADAPTER_STRICT_GREEN")
        final = json.loads(z.read("bl-final-hashes.json"))
        restored = json.loads(z.read("donor-bk-final-hashes.json"))
        assert sum(k.endswith(".olean") for k in final) == 1234
        assert sum(k.endswith(".olean") for k in restored) == 1233
        assert all(final.get(k) == h for k, h in restored.items())
        mod = ROOT+"DomainAdapter"
        assert {k for k in final.keys()-restored.keys() if k.endswith(".olean")} == {
            BIN+mod.replace(".", "/")+".olean"}
        assert all(re.fullmatch(r"[0-9a-f]{64}", h) for h in final.values())
        receipt = json.loads(z.read("bl-restoration.json"))
        assert receipt["modules"] == 1233 and receipt["run"] == 50018021510
        assert receipt["artifact"] == 17102422190 and receipt["sourcePins"] == 3
        assert receipt["sha256"] == "48e7d712282d99ed7250f03fdb146c55855bc788949cacf857cc8e1a1fc0a661"
        name = "sources/lean/"+mod.replace(".", "/")+".lean"
        assert z.read(name) == TEMPLATE.with_name("BFSSFixed52DomainAdapter.lean").read_bytes()
        roots_text(z.read(mod+".compile.log").decode(),
            ["FCP.BFSSFixed52DomainAdapter."+r for r in
             ("ambient_graph_physical_input","weak_pair_native_domain",
              "original_trial_native_domain_of_weak_pair","normalized_trial_native_domain_of_weak_pair")])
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
        for name in ("bl-final-hashes.json","bl-restoration.json","bl-qualification.log",
                     "bl-restoration.log","donor-bk-restoration.json","donor-bk-final-hashes.json"):
            (e/("donor-"+name)).write_bytes(z.read(name))
    p.unlink()
    (e/"bm-restoration.json").write_text(json.dumps({
        "run":BL_RUN,"job":BL_JOB,"artifact":BL_ART,"candidate":BL,
        "sha256":BL_HASH,"modules":1234,"sourcePins":3},indent=2)+"\n")
    print("BFSS_FIXED52_BM_BL_CLOSURE_RESTORED_GREEN", flush=True)

def qualify(e):
    s = TEMPLATE.read_text()
    assert re.findall(r"(?m)^import (\S+)$",s) == [
        ROOT+"DomainAdapter",
        "Mathlib.Analysis.Calculus.ParametricIntegral"]
    assert re.findall(r"(?m)^#print axioms (\S+)$",s) == ROOTS
    assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s)
    assert "set_option autoImplicit false" in s and "set_option warningAsError true" in s
    assert (e/"bm-restoration.json").exists()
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
    union = json.loads((e/"donor-bl-final-hashes.json").read_text())
    for suff in ("",".private",".server"):
        f = Path(str(dst)+suff)
        if f.exists():
            key = str(f.relative_to("lean"))
            restore = e/"compiled"/key
            assert key not in union and not restore.exists()
            restore.parent.mkdir(parents=True,exist_ok=True)
            restore.write_bytes(f.read_bytes())
            union[key] = digest(f)
    assert sum(k.endswith(".olean") for k in union) == 1235
    for k,v in union.items():
        assert digest(Path("lean")/k) == digest(e/"compiled"/k) == v
    subprocess.run(["git","diff","--exit-code","HEAD","--","lean"],check=True)
    (e/"bm-final-hashes.json").write_text(json.dumps(union,indent=2)+"\n")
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
