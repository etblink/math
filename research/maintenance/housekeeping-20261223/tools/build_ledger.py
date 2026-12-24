#!/usr/bin/env python3
"""Join every qualification receipt to its provider run and to the exact Git objects it names.

For each successful, non-administrative provider run the script finds the acceptance record(s), then checks:
  * the tested commit written in the record equals the provider head SHA;
  * every 40-hex token in the record is a Git object, and which tested file it names at that commit;
  * whether each tested Lean/workflow/qualifier blob is still the blob on the audited commit.

It reads Git objects and Markdown only. It never assigns or changes a qualification status.
Usage: build_ledger.py AUDITED_COMMIT DATA_DIR
"""
import collections
import json
import re
import subprocess
import sys
from pathlib import Path

audited, data = sys.argv[1], Path(sys.argv[2])
ROOT = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
SCOPES = ["lean/OAI/MathematicalPhysics/BFSS", "lean/diagnostics", ".github/workflows", "research", "contributions",
          "lean/lean-toolchain", "lean/lake-manifest.json"]
ADMIN = re.compile(r"roadmap consistency|preserv|archiv|custody|pages|deploy|evidence import|checkpoint", re.I)
HEX = re.compile(r"(?<![0-9a-f])[0-9a-f]{40}(?![0-9a-f])")
RUN = re.compile(r"(?<!\d)([345]\d{10})(?!\d)")
ACCEPT = re.compile(r"GREEN|QUALIFIED|QUALIFICATION|ACCEPT", re.I)
REJECT = re.compile(r"(^|_)RED(_|$)|FAILURE|CONTRACT_20|PRE_GATE|PREGATE|INTAKE|HANDOFF_2026_12_19|ROADMAP|README|LEDGER", re.I)


def git(*a, inp=None):
    return subprocess.run(["git", *a], cwd=ROOT, input=inp, capture_output=True, text=True, check=True).stdout


# Provider metadata
runs = {}
for f in sorted((ROOT / "research/maintenance/ci-run-index").glob("runs-0*.json")):
    for r in json.loads(f.read_text())["rows"]:
        runs[r["id"]] = {k: r[k] for k in ("name", "conclusion", "head_sha", "created_at", "run_attempt")}
new = json.loads((data / "PROVIDER_RUNS_SINCE_2026_11_27.json").read_text())
for row in new["rows"]:
    r = dict(zip(new["columns"], row))
    old = runs.get(r["id"])
    if old and old["head_sha"] != r["head_sha"]:
        raise SystemExit("provider metadata conflict " + str(r["id"]))
    runs[r["id"]] = {k: r[k] for k in ("name", "conclusion", "head_sha", "created_at", "run_attempt")} | {"workflow": r["path"]}

# Documents, read from the audited commit
docs, cites = {}, collections.defaultdict(list)
listing = [p for p in git("ls-tree", "-r", "--name-only", audited, "--", "research", "contributions").split("\n") if p.endswith(".md")]
raw = subprocess.run(["git", "cat-file", "--batch"], cwd=ROOT, input="".join(f"{audited}:{p}\n" for p in listing).encode(),
                     capture_output=True, check=True).stdout
off = 0
for p in listing:
    end = raw.index(b"\n", off)
    n = int(raw[off:end].split()[2])
    docs[p] = raw[end + 1:end + 1 + n].decode("utf8", "replace")
    off = end + 2 + n
for p, t in docs.items():
    if p.startswith("research/maintenance/"):
        continue
    for i in {int(x) for x in RUN.findall(p + "\n" + t)}:
        if i in runs:
            cites[i].append(p)


def acceptance(i, p):
    """Higher is better. None if the document is not an acceptance record for run i."""
    name, t = Path(p).name, docs[p]
    if not ACCEPT.search(name + "\n" + t[:400]) or REJECT.search(Path(p).stem.split("GREEN")[0]):
        return None
    head = str(i) in t[:1500] or str(i) in name
    if not head:
        return None
    first = RUN.search(name) or RUN.search(t)
    if int(first.group(1)) != i:  # the record is about another run and only mentions this one
        return None
    return (bool(ACCEPT.search(name)), str(i) in name, -t.find(str(i)))


history = set(git("rev-list", audited).split())
trees = {}


def tree(sha):
    if sha not in trees:
        try:
            out = git("ls-tree", "-r", sha, "--", *SCOPES)
        except subprocess.CalledProcessError:
            trees[sha] = None
            return None
        m = {}
        for line in out.splitlines():
            h, path = line.split("\t")
            m[path] = h.split()[2]
        trees[sha] = m
    return trees[sha]


now = tree(audited)
now_by_blob = collections.defaultdict(list)
for p, b in now.items():
    now_by_blob[b].append(p)

rows, orphans = [], []
candidates = sorted(i for i, r in runs.items() if r["conclusion"] == "success" and not ADMIN.search(r["name"]))
for i in candidates:
    r = runs[i]
    ranked = sorted(((acceptance(i, p), p) for p in cites[i] if acceptance(i, p)), reverse=True)
    if not ranked:
        orphans.append({"run": i, "name": r["name"], "tested_commit": r["head_sha"], "created_at": r["created_at"],
                        "cited_by": sorted(cites[i])[:6], "citations": len(cites[i])})
        continue
    p = ranked[0][1]
    t = docs[p]
    rows.append({"run": i, "receipt": p, "also": [q for _, q in ranked[1:4]], "r": r, "text": t})

tokens = sorted({h for x in rows for h in HEX.findall(x["text"])})
kinds = {}
for line in git("cat-file", "--batch-check=%(objectname) %(objecttype)", inp="\n".join(tokens) + "\n").splitlines():
    a, b = line.split()[:2]
    kinds[a] = b
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
ledger = []
for x in rows:
    r, t = x["r"], x["text"]
    at = tree(r["head_sha"])
    rev = collections.defaultdict(list)
    for p, b in (at or {}).items():
        rev[b].append(p)
    hexes = list(dict.fromkeys(HEX.findall(t)))
    named, unresolved = {}, []
    for h in hexes:
        if h == r["head_sha"] or h == MATHLIB or kinds.get(h) == "commit" or kinds.get(h) == "tree":
            continue
        paths = rev.get(h)
        if paths:
            hit = [q for q in paths if q in t or Path(q).name in t] or paths[:1]
            for q in hit:
                named[q] = h
        elif kinds.get(h) == "blob":
            named.setdefault("(blob outside tested tree) " + (now_by_blob.get(h) or ["?"])[0], h)
        else:
            unresolved.append(h)
    drift = []
    for q, b in named.items():
        if q.startswith("("):
            continue
        cur = now.get(q)
        if cur != b:
            moved = now_by_blob.get(b)
            drift.append({"path": q, "tested": b, "current": cur, "same_bytes_at": moved[0] if moved else None})
    ledger.append({
        "run": x["run"], "name": r["name"], "created_at": r["created_at"], "attempt": r["run_attempt"],
        "tested_commit": r["head_sha"], "tested_commit_in_audited_history": r["head_sha"] in history,
        "tested_tree_readable": at is not None,
        "receipt": x["receipt"], "other_records": x["also"],
        "commit_written": r["head_sha"] in t or r["head_sha"][:7] in t,
        "named_blobs": named, "unresolved_hex": unresolved, "drift": drift,
    })
scope = ("Receipt-to-run-to-object join at one audited commit. Descriptive. No status is assigned, promoted or withdrawn. "
         "Record matching is by filename and header heuristics.")
(data / "QUALIFICATION_LEDGER.json").write_text(json.dumps(
    {"schema": "qualification-ledger-v1", "audited_commit": audited, "scope": scope, "records": len(ledger), "rows": ledger}, indent=1) + "\n")
(data / "SUCCESS_RUNS_WITHOUT_ACCEPTANCE_RECORD.json").write_text(json.dumps(
    {"audited_commit": audited, "scope": "Successful non-administrative provider runs for which the heuristic found no acceptance record. A review queue, not a finding of missing evidence.", "rows": orphans}, indent=1) + "\n")
print("receipts", len(ledger), "orphan successes", len(orphans))
print("commit not written", sum(not x["commit_written"] for x in ledger), "not in audited history", sum(not x["tested_commit_in_audited_history"] for x in ledger),
      "tree unreadable", sum(not x["tested_tree_readable"] for x in ledger))
print("with named blobs", sum(bool(x["named_blobs"]) for x in ledger), "unresolved hex", sum(bool(x["unresolved_hex"]) for x in ledger), "with drift", sum(bool(x["drift"]) for x in ledger))
