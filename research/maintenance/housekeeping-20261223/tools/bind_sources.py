#!/usr/bin/env python3
"""Recover the tested Lean sources of every ledger row from the workflow and qualifier at the tested commit, then compare with the audited commit.

Many receipts name the run and commit but not the source blobs. The binding is still recoverable: the workflow that ran is in Git at the
tested commit, and it (or the qualifier script it calls) names the modules. Matching is textual, so a module can be named without being the
main target. Usage: bind_sources.py DATA_DIR
"""
import collections
import json
import re
import subprocess
import sys
from pathlib import Path

data = Path(sys.argv[1])
ROOT = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
ledger = json.loads((data / "QUALIFICATION_LEDGER.json").read_text())
audited = ledger["audited_commit"]
SCOPES = ["lean/OAI/MathematicalPhysics/BFSS", "lean/diagnostics", ".github/workflows", "research", "contributions"]
provider = {}
new = json.loads((data / "PROVIDER_RUNS_SINCE_2026_11_27.json").read_text())
for row in new["rows"]:
    r = dict(zip(new["columns"], row))
    provider[r["id"]] = r["path"].split("@")[0]

proc = subprocess.Popen(["git", "cat-file", "--batch"], cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE)
cache = {}


def blob(h):
    if h not in cache:
        proc.stdin.write((h + "\n").encode())
        proc.stdin.flush()
        head = proc.stdout.readline().split()
        if len(head) != 3:
            cache[h] = ""
            return ""
        cache[h] = proc.stdout.read(int(head[2])).decode("utf8", "replace")
        proc.stdout.read(1)
    return cache[h]


def tree(sha):
    out = subprocess.check_output(["git", "ls-tree", "-r", sha, "--", *SCOPES], cwd=ROOT, text=True)
    return {l.split("\t")[1]: l.split()[2] for l in out.splitlines()}


now = tree(audited)
have = set(now.values())
wf_name = {}
stats = collections.Counter()
out = []
for x in ledger["rows"]:
    at = tree(x["tested_commit"])
    wf = provider.get(x["run"])
    if wf not in at:
        wf = None
        for p, h in at.items():
            if p.startswith(".github/workflows/"):
                if h not in wf_name:
                    m = re.search(r"^name:\s*(.+?)\s*$", blob(h), re.M)
                    wf_name[h] = m.group(1).strip("'\"") if m else ""
                if wf_name[h] == x["name"]:
                    wf = p
                    break
    if wf is None:
        stats["workflow not found"] += 1
        out.append({"run": x["run"], "workflow": None})
        continue
    text = blob(at[wf])
    scripts = [p for p in at if p.endswith((".py", ".sh")) and "/" in p and (p in text or (Path(p).name in text and Path(p).name.startswith(("qualify", "check", "run", "verify"))))]
    body = text + "\n" + "\n".join(blob(at[p]) for p in scripts)
    words = set(re.findall(r"[A-Za-z0-9_./]+", body))
    stems = {w.split("/")[-1].removesuffix(".lean").split(".")[-1] for w in words}
    lean = {}
    for p, h in at.items():
        if not p.endswith(".lean"):
            continue
        dotted = p.removeprefix("lean/").removesuffix(".lean").replace("/", ".")
        if p in body or dotted in words or (p.startswith(("research/", "contributions/")) and Path(p).stem in stems):
            lean[p] = h
    changed = {p: {"tested": h, "current": now.get(p), "tested_bytes_elsewhere_on_audited": h in have}
               for p, h in lean.items() if now.get(p) != h}
    stats["bound"] += 1
    stats["no lean found"] += not lean
    stats["with changed or absent source"] += bool(changed)
    out.append({"run": x["run"], "workflow": wf, "workflow_blob": at[wf], "scripts": {p: at[p] for p in scripts},
                "lean_sources": len(lean), "own_sources": {p: h for p, h in list(lean.items())[:400] if len(lean) <= 40},
                "changed_since": changed})
(data / "SOURCE_BINDINGS.json").write_text(json.dumps({"audited_commit": audited, "scope": __doc__.split("Usage")[0].strip(),
    "stats": dict(stats), "rows": out}, indent=0) + "\n")
print(dict(stats))
allc = collections.Counter(p for r in out for p in r.get("changed_since", {}))
print(len(allc), "distinct changed sources")
for p, n in allc.most_common(60):
    print(n, p, "absent" if now.get(p) is None else "changed")
