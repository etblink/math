"""One-time FPQ release evidence custody; no theorem qualification or main write."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import zipfile

ROOT = Path("research/formal-papers-qualification")
INDEX = ROOT / "FPQ_RELEASE_EVIDENCE_INDEX_20261207.json"
ALLOWED = ["propext", "Classical.choice", "Quot.sound"]
REPO = "etblink/math"
BRANCH = "consolidation/fpq-1t-20261207"
FREEZE = "5ba395965deedcea2a3c7c554fc03c134fba17ea"
INDEX_BLOB = "85c2e4d99a54d0577bbf4d822f643e2b13a513d4"

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def validate(entry, archive):
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    require(digest == entry["sha256"], "ZIP SHA256 mismatch: " + str(archive))
    with zipfile.ZipFile(archive) as z:
        require(z.testzip() is None, "ZIP CRC failure")
        names = z.namelist()
        receipts = [n for n in names if n.endswith("/receipt.json")]
        require(len(receipts) == 1, "receipt missing or ambiguous")
        r = json.loads(z.read(receipts[0]))
        require(r["approved"] == entry["candidate"], "tested commit mismatch")
        require(r["status"] == entry["status"], "receipt status mismatch")
        result = dict(run_id=entry["run_id"], artifact_id=entry["artifact_id"],
                      sha256=digest, candidate=r["approved"], status=r["status"])
        if entry["status"] == "NATIVE_STRICT_REPLAY_PASS":
            roots = {k: v for d in r.values() if isinstance(d, dict)
                     for k, v in d.items() if isinstance(v, list) and k.startswith("FPQ")}
            raw = {}
            for n in names:
                if n.endswith(".log"):
                    for k, v in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",
                                           z.read(n).decode("utf-8", errors="replace")):
                        axes = [x.strip() for x in v.split(",")]
                        require(k not in raw or raw[k] == axes, "conflicting raw reports")
                        raw[k] = axes
            require(roots == raw and len(roots) == entry["root_count"], "root count/report mismatch")
            require(all(v == ALLOWED for v in roots.values()), "forbidden axiom")
            require(all(x["exit"] == 0 for x in r["steps"]), "nonzero stage")
            result["root_count"] = len(roots)
        return result

def main():
    require(os.environ.get("GITHUB_REPOSITORY") == REPO, "wrong repository")
    require(os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH, "wrong branch")
    require(git("rev-parse", "HEAD") == os.environ.get("GITHUB_SHA"), "launch checkout drift")
    require(git("hash-object", "--no-filters", str(INDEX)) == INDEX_BLOB, "catalogue drift")
    require(git("rev-parse", "HEAD:lean") == "923f89dab6e0da9c114ea5ffd5aad67993bb555b",
            "canonical Lean tree changed")
    m = json.loads(INDEX.read_text())
    require(m["frozen_research_commit"] == FREEZE and len(m["runs"]) == 23, "manifest drift")
    require(len({e["artifact_id"] for e in m["runs"]}) == 23, "duplicate artifact")
    results = []
    for e in m["runs"]:
        w = e["workflow"]
        require(git("rev-parse", FREEZE + ":" + w["original_path"]) == w["blob"], "original workflow mismatch")
        require(not Path(w["original_path"]).exists(), "historical launcher still active")
        require(git("hash-object", "--no-filters", w["archive_path"]) == w["blob"], "archived workflow mismatch")
        require(git("hash-object", "--no-filters", e["memo"]) == e["memo_blob"], "memo drift")
        archive = Path(e["archive_path"])
        require(archive.parent == ROOT / "evidence/archives", "unexpected archive path")
        require(not archive.exists(), "archive already exists")
        archive.parent.mkdir(parents=True, exist_ok=True)
        endpoint = f"repos/{REPO}/actions/artifacts/{e['artifact_id']}/zip"
        with archive.open("wb") as f:
            subprocess.run(["gh", "api", endpoint], stdout=f, check=True)
        results.append(validate(e, archive))
        print(e["gate"], e["artifact_id"], e["status"], flush=True)
    require(sum(e["status"] == "NATIVE_STRICT_REPLAY_PASS" for e in results) == 15,
            "GREEN count mismatch")
    require(results[-1]["root_count"] == 69, "final root mismatch")
    target = ROOT / "evidence/ARCHIVAL_RECEIPT_20261207.json"
    require(not target.exists(), "archival receipt already exists")
    target.write_text(json.dumps(dict(schema="fpq-archive-receipt-v1", launch=os.environ["GITHUB_SHA"],
        workflow_run=os.environ["GITHUB_RUN_ID"], frozen_source=FREEZE, workflow_blobs_verified=23,
        native_network_check="passed before archive stage", archives=results), indent=2) + "\n")
    print("FPQ_ARCHIVAL_VERIFICATION_PASS", flush=True)

if __name__ == "__main__":
    main()
