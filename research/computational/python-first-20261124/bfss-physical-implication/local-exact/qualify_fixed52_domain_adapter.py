"""FIXED52-BL: exact BK closure and one-component native domain adapter."""
import json
from pathlib import Path
import re
import subprocess
import sys

from qualify_fixed52_exchange_global import (
    BIN, ROOT, exact_job, download, safe_zip, roots_text, source, restore_binary,
)
from qualify_fixed52_exchange_shards import digest, run, check_roots
from qualify_fixed52_physical_membership import AUDITS

BK = "5b5f36023daccc4edc3716a3ba948e7af125d58a"
BK_RUN = 50018021510
BK_JOB = 154184013209
BK_ART = 17102422190
BK_SIZE = 254579557
BK_HASH = "48e7d712282d99ed7250f03fdb146c55855bc788949cacf857cc8e1a1fc0a661"
PREFIX = "OAI.MathematicalPhysics.BFSS.Contrib.Kotler."
MOD = ROOT + "DomainAdapter"
NAMESPACE = "FCP.BFSSFixed52DomainAdapter."
ROOTS = ["ambient_graph_physical_input","weak_pair_native_domain","original_trial_native_domain_of_weak_pair","normalized_trial_native_domain_of_weak_pair"]
TEMPLATE = Path(__file__).resolve().with_name("BFSSFixed52DomainAdapter.lean")
SENTINEL = "BFSS_FIXED52_BL_DOMAIN_ADAPTER_STRICT_GREEN"

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def restore(e):
    exact_job(BK_RUN, 1, BK_JOB, BK, "fixed52bk", [
        "Frozen exact-source and candidate preflight",
        "Restore exact qualified BJ closure",
        "Compile and freshly kernel replay exact AM audit donors",
        "Compile and freshly kernel replay physical membership consumer",
        "Preserve exact physical membership proof and closure"])
    p = download(e, BK_RUN, BK_ART, BK_SIZE, BK_HASH, f"bfss-fixed52-bk-physical-membership-{BK}-1")
    union = {}
    with safe_zip(p) as z:
        assert z.read("tested-sha.txt").decode().strip() == BK
        for name in ("environment-sha256.txt", "mathlib-pins.log"):
            assert z.read(name) == (e/name).read_bytes()
        pins = z.read("bk-tested-blobs.txt").decode().splitlines()
        assert len(pins) == len(set(pins)) == 3
        for line in pins:
            _, path = line.split("\t")
            assert git("ls-tree", BK, "--", path) == line
            assert git("ls-tree", "HEAD", "--", path) == line
        assert z.read("bk-restoration.log").decode().strip().endswith(
            "BFSS_FIXED52_BK_BJ_CLOSURE_RESTORED_GREEN")
        assert z.read("bk-qualification.log").decode().strip().endswith(
            "BFSS_FIXED52_BK_PHYSICAL_MEMBERSHIP_STRICT_GREEN")
        final = json.loads(z.read("bk-final-hashes.json"))
        restored = json.loads(z.read("donor-bj-final-hashes.json"))
        assert sum(k.endswith(".olean") for k in final) == 1233
        assert sum(k.endswith(".olean") for k in restored) == 1227
        assert all(final.get(k) == h for k, h in restored.items())
        mod = ROOT+"PhysicalMembership"
        assert z.read("bk-audits.log").decode().strip().endswith("BFSS_FIXED52_BK_AM_DONORS_STRICT_GREEN")
        audit_hashes = json.loads(z.read("bk-audit-hashes.json"))
        audit_keys = {BIN+"diagnostics/"+name+".olean" for name in AUDITS}
        assert {k for k in audit_hashes if k.endswith(".olean")} == audit_keys
        assert not restored.keys() & audit_hashes.keys()
        assert all(final.get(k) == h for k,h in audit_hashes.items())
        assert {k for k in final.keys()-restored.keys() if k.endswith(".olean")} == (
            {BIN+mod.replace(".", "/")+".olean"} | audit_keys)
        for name, rr in AUDITS.items():
            am = "diagnostics."+name
            roots_text(z.read(am+".compile.log").decode(),
                ["FCP.BFSSFixed52Independent."+r for r in rr])
            assert "replaying "+am in z.read(am+".replay.log").decode()
        assert all(re.fullmatch(r"[0-9a-f]{64}", h) for h in final.values())
        receipt = json.loads(z.read("bk-restoration.json"))
        assert receipt["modules"] == 1227 and receipt["run"] == 50002622367
        assert receipt["artifact"] == 17094370290 and receipt["sourcePins"] == 3
        assert receipt["sha256"] == "4976fc45742363f1084d740b4c3d453e3f94a08da5734cc241e8e0d8b8f6e973"
        name = "sources/lean/"+mod.replace(".", "/")+".lean"
        assert z.read(name) == TEMPLATE.with_name("BFSSFixed52PhysicalMembership.lean").read_bytes()
        roots_text(z.read(mod+".compile.log").decode(),
            ["FCP.BFSSFixed52PhysicalMembership."+r for r in
             ("trial_transport","originalGaussianTrial_actualGauge","original_fixed52_gauge_equivariant",
              "original_fixed52_physical","normalized_fixed52_physical","normalized_fixed52_physical_unit",
              "original_physical_unit_exists")])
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
        for name in ("bk-final-hashes.json","bk-restoration.json","bk-qualification.log",
                     "bk-restoration.log","donor-bj-restoration.json","donor-bj-final-hashes.json",
                     "bk-audits.log","bk-audit-donors.json","bk-audit-hashes.json"):
            (e/("donor-"+name)).write_bytes(z.read(name))
    p.unlink()
    (e/"bl-restoration.json").write_text(json.dumps({
        "run":BK_RUN,"job":BK_JOB,"artifact":BK_ART,"candidate":BK,
        "sha256":BK_HASH,"modules":1233,"sourcePins":3},indent=2)+"\n")
    print("BFSS_FIXED52_BL_BK_CLOSURE_RESTORED_GREEN", flush=True)

def qualify(e):
    s = TEMPLATE.read_text()
    assert re.findall(r"(?m)^import (\S+)$",s) == [
        ROOT+"PhysicalMembership",
        PREFIX+"BFSSLOC5OriginalHilbertWeakGraph",
        PREFIX+"BFSSLOC6BOriginalHaarGraphTransfer",
        PREFIX+"BFSSICDC0OriginalPhysicalCommonDomain"]
    assert re.findall(r"(?m)^#print axioms (\S+)$",s) == ROOTS
    assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s)
    assert "set_option autoImplicit false" in s and "set_option warningAsError true" in s
    assert (e/"bl-restoration.json").exists()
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
    union = json.loads((e/"donor-bk-final-hashes.json").read_text())
    for suff in ("",".private",".server"):
        f = Path(str(dst)+suff)
        if f.exists():
            key = str(f.relative_to("lean"))
            restore = e/"compiled"/key
            assert key not in union and not restore.exists()
            restore.parent.mkdir(parents=True,exist_ok=True)
            restore.write_bytes(f.read_bytes())
            union[key] = digest(f)
    assert sum(k.endswith(".olean") for k in union) == 1234
    for k,v in union.items():
        assert digest(Path("lean")/k) == digest(e/"compiled"/k) == v
    subprocess.run(["git","diff","--exit-code","HEAD","--","lean"],check=True)
    (e/"bl-final-hashes.json").write_text(json.dumps(union,indent=2)+"\n")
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
