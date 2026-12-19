"""FIXED52 donor artifact custody before provider expiry.

Downloads every artifact of the pinned donor runs for the combined endpoint
consumer, checks each against the provider's recorded size and SHA-256 digest
and its ZIP CRCs, and writes a manifest. The workflow then re-uploads the
unchanged ZIP bytes with the longest retention the repository allows.

No Lean, no build, no mathematical claim. Run from the repository root:
    python3 custody_fixed52_donor_artifacts.py download DIR
    python3 custody_fixed52_donor_artifacts.py verify DIR
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import zipfile

# label, run id, exact head SHA, attempt, reason for custody
RUNS = [
    ("G18HBD68E", 47680604891, "8171524518b94458e472e10335deecffc3ace1e0", 1,
     "independent Hardy endpoint receipts (sources rebuild from main)"),
    ("AF", 48399566171, "90c67b804b474113efd92390be09d40249dff7ef", 1,
     "AJ global assembly input downloaded by AL"),
    ("AG", 48417453436, "8cdf9bbae927ef4ab047ed8619c004bb835dba92", 1,
     "AJ global assembly proof packages downloaded by AL"),
    ("AH", 48496341153, "a04b36faf9c696f43cb620297b36e53cc9dc68aa", 1,
     "AJ paired replay evidence downloaded by AL"),
    ("AI", 48591292462, "3331929cfc71c2ba42bd95af544e3828ab009c41", 1,
     "AJ universal block certificate downloaded by AL"),
    ("AL", 48683264259, "e4311692fda5f1fbe340e07d5f245b02a063c023", 1,
     "Haar fixedness evidence and compiled objects"),
    ("BS", 50374232342, "e3b1781a7f7d5e0770dd11e0fd90e398de53c33e", 1,
     "closure restored by BT"),
    ("BT", 50391328310, "30fabb1b7c5c7b5832eb22364672c5c025b9e83b", 1,
     "1242-module closure for the combined consumer"),
]
SENTINEL = "BFSS_FIXED52_DONOR_ARTIFACT_CUSTODY_COMPLETE"


def api(path):
    out = subprocess.check_output(["gh", "api", "--paginate", "--slurp", path], text=True)
    pages = json.loads(out)
    assert isinstance(pages, list) and pages, path
    return pages


def sha256(p):
    h = hashlib.sha256()
    with p.open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def download(e):
    repo = os.environ["GITHUB_REPOSITORY"]
    zips = e / "zips"
    zips.mkdir(parents=True, exist_ok=False)
    manifest = []
    for label, run_id, head, attempt, reason in RUNS:
        run = api(f"repos/{repo}/actions/runs/{run_id}")[0]
        assert run["head_sha"] == head, (label, run["head_sha"])
        assert run["status"] == "completed" and run["conclusion"] == "success", label
        assert run["run_attempt"] == attempt, (label, run["run_attempt"])
        pages = api(f"repos/{repo}/actions/runs/{run_id}/artifacts?per_page=100")
        arts = [a for page in pages for a in page["artifacts"]]
        assert arts and len({a["id"] for a in arts}) == len(arts), label
        assert pages[0]["total_count"] == len(arts), (label, pages[0]["total_count"], len(arts))
        for a in sorted(arts, key=lambda x: x["id"]):
            assert not a["expired"], (label, a["name"])
            assert re.fullmatch(r"[A-Za-z0-9._-]+", a["name"]), a["name"]
            p = zips / f"{label}-{run_id}-{a['id']}-{a['name']}.zip"
            assert not p.exists()
            subprocess.run([
                "curl", "--fail", "--silent", "--show-error", "--location", "--retry", "5",
                "--retry-all-errors", "--max-time", "1200",
                "-H", "Authorization: Bearer " + os.environ["GH_TOKEN"],
                "-H", "Accept: application/vnd.github+json",
                f"https://api.github.com/repos/{repo}/actions/artifacts/{a['id']}/zip",
                "-o", str(p)], check=True)
            size = p.stat().st_size
            digest = sha256(p)
            assert size == a["size_in_bytes"], (p.name, size, a["size_in_bytes"])
            provider = a.get("digest")
            if provider is not None:
                assert provider == "sha256:" + digest, (p.name, provider, digest)
            with zipfile.ZipFile(p) as z:
                bad = z.testzip()
                assert bad is None, (p.name, bad)
                members = len(z.infolist())
            manifest.append({
                "label": label, "run": run_id, "head_sha": head, "attempt": attempt,
                "reason": reason, "artifact": a["id"], "name": a["name"],
                "bytes": size, "sha256": digest, "provider_digest": provider,
                "provider_expires_at": a["expires_at"], "zip_members": members,
                "custody_file": p.name})
            print(f"CUSTODY {label} {a['id']} {a['name']} {size} {digest}", flush=True)
    (e / "custody-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    counts = {}
    for m in manifest:
        counts[m["label"]] = counts.get(m["label"], 0) + 1
    summary = {"artifacts": len(manifest), "bytes": sum(m["bytes"] for m in manifest),
               "per_run": counts,
               "provider_digest_missing": sum(m["provider_digest"] is None for m in manifest),
               "repository_retention_days": os.environ.get("GITHUB_RETENTION_DAYS")}
    (e / "custody-summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary), flush=True)
    verify(e)


def listing(e):
    """Metadata-only dry run: check runs and list artifacts, download nothing."""
    repo = os.environ["GITHUB_REPOSITORY"]
    n = b = 0
    for label, run_id, head, attempt, _ in RUNS:
        run = api(f"repos/{repo}/actions/runs/{run_id}")[0]
        assert run["head_sha"] == head and run["conclusion"] == "success", label
        assert run["run_attempt"] == attempt, label
        pages = api(f"repos/{repo}/actions/runs/{run_id}/artifacts?per_page=100")
        arts = [a for page in pages for a in page["artifacts"]]
        assert pages[0]["total_count"] == len(arts), label
        assert not any(a["expired"] for a in arts), label
        n += len(arts); b += sum(a["size_in_bytes"] for a in arts)
        print(label, run_id, len(arts), min(a["expires_at"] for a in arts), flush=True)
    print(f"LIST artifacts={n} bytes={b}", flush=True)


def verify(e):
    manifest = json.loads((e / "custody-manifest.json").read_text())
    files = sorted(p.name for p in (e / "zips").iterdir())
    assert files == sorted(m["custody_file"] for m in manifest)
    for m in manifest:
        p = e / "zips" / m["custody_file"]
        assert p.stat().st_size == m["bytes"] and sha256(p) == m["sha256"], p.name
    assert {m["label"] for m in manifest} == {r[0] for r in RUNS}
    print(SENTINEL, flush=True)


if __name__ == "__main__":
    op, directory = sys.argv[1:]
    e = Path(directory).resolve()
    {"download": download, "verify": verify, "list": listing}[op](e)
