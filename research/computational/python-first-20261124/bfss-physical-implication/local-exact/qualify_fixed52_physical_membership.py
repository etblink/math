"""FIXED52-BK: exact BJ closure and original normalized physical witness."""
import json
from pathlib import Path
import re
import subprocess
import sys

from qualify_fixed52_exchange_global import (
    BIN, ROOT, exact_job, download, safe_zip, roots_text, source, restore_binary,
)
from qualify_fixed52_exchange_shards import digest, run, check_roots

BJ = "4c56b89219ff3c11c2b9525239024ee6f0efe8e3"
BJ_RUN = 50002622367
BJ_JOB = 154132658158
BJ_ART = 17094370290
BJ_SIZE = 254244822
BJ_HASH = "4976fc45742363f1084d740b4c3d453e3f94a08da5734cc241e8e0d8b8f6e973"
PREFIX = "OAI.MathematicalPhysics.BFSS.Contrib.Kotler."
MOD = ROOT + "PhysicalMembership"
NAMESPACE = "FCP.BFSSFixed52PhysicalMembership."
ROOTS = ["trial_transport","originalGaussianTrial_actualGauge","original_fixed52_gauge_equivariant","original_fixed52_physical","normalized_fixed52_physical","normalized_fixed52_physical_unit","original_physical_unit_exists"]
TEMPLATE = Path(__file__).resolve().with_name("BFSSFixed52PhysicalMembership.lean")
SENTINEL = "BFSS_FIXED52_BK_PHYSICAL_MEMBERSHIP_STRICT_GREEN"

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def restore(e):
    exact_job(BJ_RUN, 1, BJ_JOB, BJ, "fixed52bj", [
        "Frozen exact-source and candidate preflight",
        "Restore exact qualified BI closure",
        "Compile and freshly kernel replay profile consumer",
        "Preserve exact profile proof and closure"])
    p = download(e, BJ_RUN, BJ_ART, BJ_SIZE, BJ_HASH, f"bfss-fixed52-bj-profile-binding-{BJ}-1")
    union = {}
    with safe_zip(p) as z:
        assert z.read("tested-sha.txt").decode().strip() == BJ
        for name in ("environment-sha256.txt", "mathlib-pins.log"):
            assert z.read(name) == (e/name).read_bytes()
        pins = z.read("bj-tested-blobs.txt").decode().splitlines()
        assert len(pins) == len(set(pins)) == 3
        for line in pins:
            _, path = line.split("\t")
            assert git("ls-tree", BJ, "--", path) == line
            assert git("ls-tree", "HEAD", "--", path) == line
        assert z.read("bj-restoration.log").decode().strip().endswith(
            "BFSS_FIXED52_BJ_BI_CLOSURE_RESTORED_GREEN")
        assert z.read("bj-qualification.log").decode().strip().endswith(
            "BFSS_FIXED52_BJ_PROFILE_STRICT_GREEN")
        final = json.loads(z.read("bj-final-hashes.json"))
        restored = json.loads(z.read("donor-bi-final-hashes.json"))
        assert sum(k.endswith(".olean") for k in final) == 1227
        assert sum(k.endswith(".olean") for k in restored) == 1226
        assert all(final.get(k) == h for k, h in restored.items())
        mod = ROOT+"ProfileBinding"
        assert {k for k in final.keys()-restored.keys() if k.endswith(".olean")} == {
            BIN+mod.replace(".", "/")+".olean"}
        assert all(re.fullmatch(r"[0-9a-f]{64}", h) for h in final.values())
        receipt = json.loads(z.read("bj-restoration.json"))
        assert receipt["modules"] == 1226 and receipt["run"] == 49991489386
        assert receipt["artifact"] == 17089486009 and receipt["sourcePins"] == 3
        assert receipt["sha256"] == "ef8644f59abd05f4daa2bc943e51e28a2915dea4e9277c56b70423a3b5ae034b"
        name = "sources/lean/"+mod.replace(".", "/")+".lean"
        assert z.read(name) == TEMPLATE.with_name("BFSSFixed52ProfileBinding.lean").read_bytes()
        roots_text(z.read(mod+".compile.log").decode(),
            ["FCP.BFSSFixed52ProfileBinding."+r for r in
             ("radialCone_preimage","sphereArea_map","profileSphere_preserving",
              "actualAxis_apply","projectionSq_actualGauge","profileQuadratic_actualGauge",
              "gaussianProfile_actualGauge")])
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
        for name in ("bj-final-hashes.json","bj-restoration.json","bj-qualification.log",
                     "bj-restoration.log","donor-bi-restoration.json","donor-bi-final-hashes.json"):
            (e/("donor-"+name)).write_bytes(z.read(name))
    p.unlink()
    (e/"bk-restoration.json").write_text(json.dumps({
        "run":BJ_RUN,"job":BJ_JOB,"artifact":BJ_ART,"candidate":BJ,
        "sha256":BJ_HASH,"modules":1227,"sourcePins":3},indent=2)+"\n")
    print("BFSS_FIXED52_BK_BJ_CLOSURE_RESTORED_GREEN", flush=True)


AUDITS = {
    "BFSSFixed52PolynomialCoresAudit": [
        "original_polynomial_trial_hasDerivAt_zero"
    ],
    "BFSSFixed52GaussianProfileAudit": [
        "original_gaussian_trial_hasDerivAt_zero"
    ],
    "BFSSFixed52YukawaAnchorAudit": [
        "original_fixed52_yukawa_anchor_ne_zero",
        "original_fixed52_gaussian_first_jet_ne_zero",
        "original_fixed52_gaussian_trial_ne_zero"
    ],
    "BFSSFixed52HilbertMassAudit": [
        "original_fixed52_hilbert_representative",
        "original_fixed52_hilbert_mass_pos",
        "normalized_fixed52_hilbert_trial_norm"
    ],
    "BFSSFixed52GaugeScalarsAudit": [
        "original_fixed52_rowGram_gauge",
        "original_fixed52_gauge_scalar_invariants",
        "original_fixed52_physical_of_gauge",
        "normalized_fixed52_physical_of_gauge"
    ]
}

def audits(e):
    evidence = {}
    hashes = {}
    for name, roots in AUDITS.items():
        mod = "diagnostics."+name
        rel = Path("diagnostics")/(name+".lean")
        out = Path(BIN)/rel.with_suffix(".olean")
        path = Path("lean")/out
        assert not path.exists()
        src = Path("lean")/rel
        assert git("ls-tree", BJ, "--", str(src)) == git("ls-tree", "HEAD", "--", str(src))
        source_hash = digest(src)
        run(["timeout","--kill-after=10s","300s","lake","env","lean","-R",".",
             "-DElab.async=false","-DautoImplicit=false","-DwarningAsError=true",
             "-o",str(out),str(rel)],e/(mod+".compile.log"),"lean")
        check_roots(e/(mod+".compile.log"),["FCP.BFSSFixed52Independent."+r for r in roots])
        binary_hash = digest(path)
        run(["timeout","--kill-after=10s","300s","lake","env","leanchecker","-v",mod],
            e/(mod+".replay.log"),"lean")
        assert "replaying "+mod in (e/(mod+".replay.log")).read_text()
        assert digest(path) == binary_hash and digest(src) == source_hash
        source(e, mod, src.read_bytes())
        for suff in ("",".private",".server"):
            f = Path(str(path)+suff)
            if f.exists():
                key = str(f.relative_to("lean"))
                dst = e/"compiled"/key
                assert key not in hashes and not dst.exists()
                dst.parent.mkdir(parents=True,exist_ok=True)
                dst.write_bytes(f.read_bytes())
                hashes[key] = digest(f)
        evidence[mod] = {"source":source_hash,"olean":binary_hash}
    assert sum(k.endswith(".olean") for k in hashes) == len(AUDITS)
    (e/"bk-audit-hashes.json").write_text(json.dumps(hashes,indent=2)+"\n")
    (e/"bk-audit-donors.json").write_text(json.dumps(evidence,indent=2)+"\n")
    print("BFSS_FIXED52_BK_AM_DONORS_STRICT_GREEN",flush=True)

def qualify(e):
    s = TEMPLATE.read_text()
    assert re.findall(r"(?m)^import (\S+)$",s) == [
        ROOT+"ProfileBinding",
        "diagnostics.BFSSFixed52GaugeScalarsAudit"]
    assert re.findall(r"(?m)^#print axioms (\S+)$",s) == ROOTS
    assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b",s)
    assert "set_option autoImplicit false" in s and "set_option warningAsError true" in s
    assert (e/"bk-restoration.json").exists()
    assert (e/"bk-audit-donors.json").exists()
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
    union = json.loads((e/"donor-bj-final-hashes.json").read_text())
    audits = json.loads((e/"bk-audit-hashes.json").read_text())
    assert not union.keys() & audits.keys()
    assert sum(k.endswith(".olean") for k in audits) == len(AUDITS)
    union.update(audits)
    for suff in ("",".private",".server"):
        f = Path(str(dst)+suff)
        if f.exists():
            key = str(f.relative_to("lean"))
            restore = e/"compiled"/key
            assert key not in union and not restore.exists()
            restore.parent.mkdir(parents=True,exist_ok=True)
            restore.write_bytes(f.read_bytes())
            union[key] = digest(f)
    assert sum(k.endswith(".olean") for k in union) == 1233
    for k,v in union.items():
        assert digest(Path("lean")/k) == digest(e/"compiled"/k) == v
    subprocess.run(["git","diff","--exit-code","HEAD","--","lean"],check=True)
    (e/"bk-final-hashes.json").write_text(json.dumps(union,indent=2)+"\n")
    print(SENTINEL, flush=True)

if __name__ == "__main__":
    op, directory = sys.argv[1:]
    e = Path(directory).resolve()
    if op == "restore":
        restore(e)
    elif op == "audits":
        audits(e)
    elif op == "qualify":
        qualify(e)
    else:
        raise ValueError(op)
