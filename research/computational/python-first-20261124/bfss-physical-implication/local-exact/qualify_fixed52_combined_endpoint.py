"""FIXED52-BU: combine the qualified BT, AL and G18HBD68E closures and check one consumer.

Operations (run from the repository root inside the BU workflow):
  custody  BU_DIR RECEIVED     restore AF/AG/AH/AI into AL's received layout, keep BT closure ZIP
  restore  BU_DIR AL_DIR       restore BT's 1242-module closure, byte-equal on any overlap
  qualify  BU_DIR AL_DIR       compile and replay the combined consumer, collect the closure

Inputs come only from the custody run 50510177934, checked against the custody receipt
committed on main. No theorem is promoted by this script; the workflow's sentinels and
root axiom reports carry the evidence.
"""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import sys
import zipfile

HERE = Path(__file__).resolve().parent
CUSTODY_RECEIPT = HERE.parent / "fixed52_donor_custody_receipt_2026_12_19.json"
CUSTODY_RUN = 50510177934
CUSTODY_ART = 17318936734
CUSTODY_NAME = "bfss-fixed52-donor-custody-zips-99910de6739b1ddae9b79a49f357446660ee41e4-1"
CUSTODY_SIZE = 1706348525
CUSTODY_HASH = "8f5f0b9ff7f1e996638f5f58ddb5ded400c882daa3106e2d4ec3588f4ff73a20"
RUN_OF = {"G18HBD68E": 47680604891, "AF": 48399566171, "AG": 48417453436, "AH": 48496341153,
          "AI": 48591292462, "AL": 48683264259, "BS": 50374232342, "BT": 50391328310}

AF = "90c67b804b474113efd92390be09d40249dff7ef"
AG = "8cdf9bbae927ef4ab047ed8619c004bb835dba92"
AH = "a04b36faf9c696f43cb620297b36e53cc9dc68aa"
AI = "3331929cfc71c2ba42bd95af544e3828ab009c41"

BT = "30fabb1b7c5c7b5832eb22364672c5c025b9e83b"
BT_RUN = 50391328310
BT_JOB = 155469796118
BT_ART = 17270529900
BT_SIZE = 256122395
BT_HASH = "7f8d24ef019deb864f4bfad786c9d975b64e09f2c81a9ef48c9b929aa204afbd"
BT_LEAN_TREE = "a04d9ec7612de53869a840c48d293c337a50a9d5"
BT_MOD = "diagnostics.Fixed52ExchangeChunks.WeightedIntegral"
BT_ROOTS = ["hilbert_sq_integral", "weightedChargeField_norm_sq", "charge_sq_integrable",
            "radial_charge_sq_integrable", "weightedChargeL2_sq_integral_split", "literalMass_eq",
            "literalMass_pos", "ordinaryChargeL2_sq_integral", "normalized_native_energy_integral",
            "normalized_weighted_energy_quotient", "normalized_weighted_energy_integral",
            "fixed52_quarter_energy_iff"]

BIN = ".lake/build/lib/lean/"
SUFFIXES = (".olean", ".olean.private", ".olean.server")
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
BAD = ("error:", "error(lean.", "sorryAx", "unsolved goals", "unknown identifier")

MOD = "diagnostics.BFSSFixed52CombinedEndpoint"
NS = "FCP.BFSSFixed52CombinedEndpoint."
ROOTS = ["normalized_native_input_unit", "normalized_native_input_haar_fixed",
         "quarter_weighted_kernel", "quarter_literal_kernel", "quarter_margin_nonzero_kernel"]
TEMPLATE = HERE / "candidates" / "BFSSFixed52CombinedEndpoint.lean"
E68_DONORS = {
    "P3AuxHardyG18HBD51OriginalSmoothHaarCoreAudit": ["FCP.BFSSP3AuxHardyG18HBD51Independent.original_pointwise_column_average_smoothCore"],
    "P3AuxHardyG18HBD52OriginalInvariantHaarCoreAudit": ["FCP.BFSSP3AuxHardyG18HBD52Independent.original_pointwise_column_average_invariantCore"],
    "P3AuxHardyG18HBD53OriginalSecondChargeJointApproximationAudit": ["FCP.BFSSP3AuxHardyG18HBD53Independent.original_paired_second_charge_joint_core_near"],
    "P3AuxHardyG18HBD57OriginalJointGraphHaarRepresentativesAudit": ["FCP.BFSSP3AuxHardyG18HBD57Independent.original_smooth_haar_columns_near_intertwining_graph"],
    "P3AuxHardyG18HBD58OriginalFixedSecondChargeSmoothColumnsAudit": ["FCP.BFSSP3AuxHardyG18HBD58Independent.original_fixed_second_charge_smooth_covariant_graph_near"],
    "P3AuxHardyG18HBD68DSecondChargeHardyTransferAudit": ["FCP.BFSSP3AuxHardyG18HBD68DIndependent.original_fixed_second_charge_regulatedHardy"],
}
E68_NATIVE = ["FCP.BFSSP3AuxHardyG18HBD68E.pairedPhysicalHaarProjection_properties",
              "FCP.BFSSP3AuxHardyG18HBD68E.pairedPhysicalHaarProjection_reducesHamiltonian",
              "FCP.BFSSP3AuxHardyG18HBD68E.pairedKernel_of_fixed_weighted_trial_of_aggregate"]
E68_AUDIT = ["FCP.BFSSP3AuxHardyG18HBD68EIndependent.original_fixed_aggregate_regulatedHardy",
             "FCP.BFSSP3AuxHardyG18HBD68EIndependent.original_kernel_of_fixed_weighted_trial"]
SENTINEL = "BFSS_FIXED52_BU_COMBINED_ENDPOINT_STRICT_GREEN"


def digest(p):
    h = hashlib.sha256()
    with Path(p).open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def api(path):
    return json.loads(subprocess.check_output(["gh", "api", path], text=True))


def run(cmd, log, cwd="lean"):
    print("BU RUN", " ".join(cmd), flush=True)
    with Path(log).open("w") as f:
        proc = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        for line in proc.stdout:
            print(line, end="", flush=True)
            f.write(line)
        code = proc.wait()
    assert code == 0, (log, code)


def check_roots(text, expected):
    assert not any(b in text for b in BAD)
    reports = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)
    assert [n for n, _ in reports] == expected, (reports, expected)
    for n, ax in reports:
        assert {a.strip() for a in ax.split(",") if a.strip()} <= ALLOW, (n, ax)


def safe_members(z):
    infos = z.infolist()
    seen = set()
    for i in infos:
        p = PurePosixPath(i.filename)
        assert p.parts and not p.is_absolute() and ".." not in p.parts and "\\" not in i.filename, i.filename
        assert p not in seen, i.filename
        seen.add(p)
        mode = (i.external_attr >> 16) & 0xFFFF
        assert not stat.S_ISLNK(mode), i.filename
        assert i.is_dir() or stat.S_IFMT(mode) in (0, stat.S_IFREG), i.filename
    assert sum(i.file_size for i in infos) < 8_000_000_000
    return infos


def exact_run_and_job(run_id, attempt, job_id, head, job_name, steps):
    repo = os.environ["GITHUB_REPOSITORY"]
    r = api(f"repos/{repo}/actions/runs/{run_id}")
    assert r["head_sha"] == head and r["status"] == "completed" and r["conclusion"] == "success"
    jobs = api(f"repos/{repo}/actions/runs/{run_id}/attempts/{attempt}/jobs?per_page=100")["jobs"]
    found = [j for j in jobs if j["id"] == job_id]
    assert len(found) == 1 and found[0]["name"] == job_name and found[0]["conclusion"] == "success"
    actual = {s["name"]: s["conclusion"] for s in found[0]["steps"]}
    assert all(actual.get(s) == "success" for s in steps), actual


def custody(bu, received):
    """Download the custody ZIP once, verify every needed inner ZIP, extract AL's layout."""
    repo = os.environ["GITHUB_REPOSITORY"]
    rows = json.loads(CUSTODY_RECEIPT.read_text())
    assert rows["run"] == CUSTODY_RUN and rows["custody_artifacts"][0]["id"] == CUSTODY_ART
    donors = {(d["label"], d["name"]): d for d in rows["donors"]}
    assert len(donors) == 168
    exact_run_and_job(CUSTODY_RUN, 1, 155852513567, "99910de6739b1ddae9b79a49f357446660ee41e4",
                      "fixed52custody", ["Exact candidate preflight",
                                         "Download and verify every donor artifact",
                                         "Preserve unchanged donor ZIP bytes"])
    a = api(f"repos/{repo}/actions/artifacts/{CUSTODY_ART}")
    assert a["name"] == CUSTODY_NAME and a["workflow_run"]["id"] == CUSTODY_RUN and not a["expired"]
    assert a["size_in_bytes"] == CUSTODY_SIZE and a["digest"] == "sha256:" + CUSTODY_HASH
    outer = bu / "custody-outer.zip"
    subprocess.run(["curl", "--fail", "--silent", "--show-error", "--location", "--retry", "5",
                    "--retry-all-errors", "--max-time", "1800",
                    "-H", "Authorization: Bearer " + os.environ["GH_TOKEN"],
                    "-H", "Accept: application/vnd.github+json",
                    f"https://api.github.com/repos/{repo}/actions/artifacts/{CUSTODY_ART}/zip",
                    "-o", str(outer)], check=True)
    assert outer.stat().st_size == CUSTODY_SIZE and digest(outer) == CUSTODY_HASH

    afstem = f"bfss-fixed52-af-cross-shard-replay-{AF}-1-"
    agstem = f"bfss-fixed52-ag-remaining-shards-{AG}-1-shard-"
    ahstem = f"bfss-fixed52-ah-paired-replay-{AH}-1-pair-"
    wanted = [("AF", afstem + s, received / "af" / (afstem + s)) for s in ("shard-0", "shard-1", "receiver")]
    wanted += [("AG", agstem + str(i), received / "ag" / (agstem + str(i))) for i in range(2, 64)]
    wanted += [("AH", ahstem + str(i), received / "ah" / (ahstem + str(i))) for i in range(2, 64, 2)]
    wanted += [("AI", f"bfss-fixed52-ai-block-check-{AI}-1", received / "ai")]
    wanted += [("BT", f"bfss-fixed52-bt-weighted-integral-{BT}-1", None)]
    restored = []
    inventory = []
    with zipfile.ZipFile(outer) as oz:
        names = {i.filename for i in safe_members(oz)}
        assert len(names) == 168
        for label, name, target in wanted:
            d = donors[(label, name)]
            member = f"{label}-{RUN_OF[label]}-{d['artifact']}-{name}.zip"
            assert member in names, member
            inner = bu / "inner.zip" if target is not None else bu / "bt-closure.zip"
            h = hashlib.sha256()
            with oz.open(member) as src, inner.open("wb") as dst:
                for block in iter(lambda: src.read(1 << 20), b""):
                    h.update(block)
                    dst.write(block)
            assert inner.stat().st_size == d["bytes"] and h.hexdigest() == d["sha256"], member
            if target is not None:
                with zipfile.ZipFile(inner) as z:
                    safe_members(z)
                    assert z.testzip() is None, member
                    target.mkdir(parents=True, exist_ok=False)
                    z.extractall(target)
                inner.unlink()
            if label == "AG":
                assert (target / "tested-sha.txt").read_text().strip() == AG
                assert (target / "shard-id.txt").read_text().strip() == name.rsplit("-", 1)[1]
                assert (target / "qualification.log").read_text().strip() == \
                    "BFSS_FIXED52_AG_TRANSFER_SOURCE_INDEPENDENT_STRICT_GREEN"
                assert (target / "compiled-manifest.json").is_file()
                assert (target / "generated/manifest.json").is_file()
                inventory.append({"id": d["artifact"], "name": name, "digest": "sha256:" + d["sha256"],
                                  "size_in_bytes": d["bytes"]})
            restored.append({"label": label, "name": name, "artifact": d["artifact"], "sha256": d["sha256"]})
            print(f"CUSTODY-RESTORED {label} {d['artifact']} {name} {d['sha256']}", flush=True)
    outer.unlink()
    assert len(inventory) == 62 and len(restored) == 3 + 62 + 31 + 1 + 1
    (bu / "ag-artifact-inventory.json").write_text(json.dumps(inventory, indent=2, sort_keys=True) + "\n")
    (bu / "custody-restoration.json").write_text(json.dumps(restored, indent=2) + "\n")
    print("BFSS_FIXED52_BU_CUSTODY_RESTORE_PASS", flush=True)


def restore(bu, al):
    """Restore BT's exact closure; any object that already exists must be byte-identical."""
    exact_run_and_job(BT_RUN, 1, BT_JOB, BT, "fixed52bt", [
        "Frozen exact-source and candidate preflight", "Restore exact qualified BS closure",
        "Compile and freshly kernel replay weighted integral consumer",
        "Preserve exact weighted integral proof and closure"])
    assert subprocess.check_output(["git", "rev-parse", "HEAD:lean"], text=True).strip() == BT_LEAN_TREE
    p = bu / "bt-closure.zip"
    assert p.stat().st_size == BT_SIZE and digest(p) == BT_HASH
    overlap, added = {}, {}
    with zipfile.ZipFile(p) as z:
        safe_members(z)
        assert z.read("tested-sha.txt").decode().strip() == BT
        for name in ("environment-sha256.txt", "mathlib-pins.log"):
            assert z.read(name) == (al / name).read_bytes(), name
        pins = z.read("bt-tested-blobs.txt").decode().splitlines()
        assert len(pins) == len(set(pins)) == 3
        for line in pins:
            _, path = line.split("\t")
            assert subprocess.check_output(["git", "ls-tree", BT, "--", path], text=True).strip() == line
            assert subprocess.check_output(["git", "ls-tree", "HEAD", "--", path], text=True).strip() == line
        assert z.read("bt-restoration.log").decode().strip().endswith("BFSS_FIXED52_BT_BS_CLOSURE_RESTORED_GREEN")
        assert z.read("bt-qualification.log").decode().strip().endswith("BFSS_FIXED52_BT_WEIGHTED_INTEGRAL_STRICT_GREEN")
        final = json.loads(z.read("bt-final-hashes.json"))
        donor = json.loads(z.read("donor-bs-final-hashes.json"))
        assert sum(k.endswith(".olean") for k in final) == 1242
        assert all(final.get(k) == h for k, h in donor.items())
        assert {k for k in final.keys() - donor.keys() if k.endswith(".olean")} == {
            BIN + BT_MOD.replace(".", "/") + ".olean"}
        check_roots(z.read(BT_MOD + ".compile.log").decode(), ["FCP.BFSSFixed52WeightedIntegral." + r for r in BT_ROOTS])
        assert "replaying " + BT_MOD in z.read(BT_MOD + ".replay.log").decode()
        src = "sources/lean/" + BT_MOD.replace(".", "/") + ".lean"
        assert z.read(src) == (HERE / "BFSSFixed52WeightedIntegral.lean").read_bytes()
        for name in z.namelist():
            if name.startswith("sources/lean/") and name.endswith(".lean"):
                dst = Path("lean") / name.removeprefix("sources/lean/")
                data = z.read(name)
                if dst.exists():
                    assert dst.read_bytes() == data, dst
                else:
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    dst.write_bytes(data)
        for rel, h in sorted(final.items()):
            assert rel.startswith(BIN) and rel.endswith(SUFFIXES) and ".." not in PurePosixPath(rel).parts
            data = z.read("compiled/" + rel)
            assert hashlib.sha256(data).hexdigest() == h, rel
            dst = Path("lean") / rel
            if dst.exists():
                assert digest(dst) == h, ("overlap differs", rel)
                overlap[rel] = h
            else:
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_bytes(data)
                added[rel] = h
        for name in ("bt-final-hashes.json", "bt-restoration.json", "bt-qualification.log", "bt-restoration.log"):
            (bu / ("donor-" + name)).write_bytes(z.read(name))
    p.unlink()
    (bu / "bu-bt-restoration.json").write_text(json.dumps(
        {"run": BT_RUN, "attempt": 1, "job": BT_JOB, "artifact": BT_ART, "candidate": BT, "sha256": BT_HASH,
         "objects": len(final), "added": len(added), "byte_identical_overlap": sorted(overlap)}, indent=2) + "\n")
    print(f"BT objects={len(final)} added={len(added)} byte_identical_overlap={len(overlap)}", flush=True)
    for rel in sorted(overlap):
        print("OVERLAP-IDENTICAL", rel, flush=True)
    print("BFSS_FIXED52_BU_BT_CLOSURE_RESTORED_GREEN", flush=True)


def qualify(bu, al):
    s = TEMPLATE.read_text()
    assert re.findall(r"(?m)^import (\S+)$", s) == [
        BT_MOD, "diagnostics.BFSSFixed52HaarAudit", "diagnostics.P3AuxHardyG18HBD68EWeightedRangeEndpointAudit"]
    assert re.findall(r"(?m)^#print axioms (\S+)$", s) == ROOTS
    assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|maxHeartbeats)\b", s)
    assert "set_option autoImplicit false" in s and "set_option warningAsError true" in s
    assert (al / "al-qualification.log").read_text().splitlines()[-1] == \
        "BFSS_FIXED52_AL_NORMALIZED_ORIGINAL_HAAR_FIXEDNESS_STRICT_GREEN"
    assert (bu / "bu-bt-restoration.json").exists()
    for module, roots in E68_DONORS.items():
        check_roots((bu / f"68e-{module}.log").read_text(), roots)
    check_roots((bu / "68e-native.log").read_text(), E68_NATIVE)
    check_roots((bu / "68e-audit.log").read_text(), E68_AUDIT)

    rel = Path(MOD.replace(".", "/") + ".lean")
    src = Path("lean") / rel
    assert not src.exists()
    src.write_text(s)
    shutil.copyfile(src, bu / "BFSSFixed52CombinedEndpoint.lean")
    out = Path(BIN) / rel.with_suffix(".olean")
    assert not (Path("lean") / out).exists()
    run(["/usr/bin/time", "-f", "wall_seconds=%e max_rss_kib=%M exit=%x", "-o", str(bu / (MOD + "-time.txt")),
         "timeout", "--kill-after=10s", "600s", "lake", "env", "lean", "-R", ".", "-DElab.async=false",
         "-DautoImplicit=false", "-DwarningAsError=true", "-o", str(out), str(rel)], bu / (MOD + ".compile.log"))
    check_roots((bu / (MOD + ".compile.log")).read_text(), [NS + r for r in ROOTS])
    h = digest(Path("lean") / out)
    for m in (MOD, "diagnostics.P3AuxHardyG18HBD68EWeightedRangeEndpointAudit"):
        run(["timeout", "--kill-after=10s", "600s", "lake", "env", "leanchecker", "-v", m], bu / (m + ".replay.log"))
        assert "replaying " + m in (bu / (m + ".replay.log")).read_text()
    assert digest(Path("lean") / out) == h

    # Closure for later consumers: every manually compiled or restored object.
    closure = {}
    bt_final = json.loads((bu / "donor-bt-final-hashes.json").read_text())
    base = Path("lean") / BIN
    for p in sorted(base.rglob("*")):
        if not p.is_file() or not str(p).endswith(SUFFIXES):
            continue
        r = str(p.relative_to("lean"))
        manual = r.startswith(BIN + "diagnostics/") or "/Fixed52Generated/" in r or r in (
            BIN + "OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSFixed52ByteParity.olean",
            BIN + "OAI/MathematicalPhysics/BFSS/Contrib/Kotler/P3AuxHardyG18HBD68EWeightedRangeEndpoint.olean")
        bt_restored = r in bt_final
        if manual or bt_restored:
            closure[r] = digest(p)
            dst = bu / "compiled" / r
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(p, dst)
    assert BIN + MOD.replace(".", "/") + ".olean" in closure
    (bu / "bu-final-hashes.json").write_text(json.dumps(closure, indent=2) + "\n")
    subprocess.run(["git", "diff", "--exit-code", "HEAD", "--", "lean"], check=True)
    print(f"closure_objects={len(closure)} olean={sum(k.endswith('.olean') for k in closure)}", flush=True)
    print(SENTINEL, flush=True)


if __name__ == "__main__":
    op, first, second = sys.argv[1:]
    a, b = Path(first).resolve(), Path(second).resolve()
    {"custody": custody, "restore": restore, "qualify": qualify}[op](a, b)
