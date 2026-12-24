#!/usr/bin/env python3
"""Content of remote branches that is not reachable from the audited commit. Needs `git fetch origin '+refs/heads/*:refs/remotes/origin/*'`.

Usage: side_branches.py COMMIT DATA_DIR
"""
import collections
import json
import subprocess
import sys
from pathlib import Path

commit, data = sys.argv[1], Path(sys.argv[2])


def git(*a):
    return subprocess.check_output(["git", *a], text=True)


def tree(r):
    return {l.split("\t")[1]: l.split()[2] for l in git("ls-tree", "-r", r).splitlines()}


base = tree(commit)
known = set(base.values())
for r in ("origin/archive/pre-consolidation-research-20261128", "origin/archive/pre-gc-evidence-20261128"):
    known |= set(tree(r).values())
ledger = json.loads((data / "QUALIFICATION_LEDGER.json").read_text())["rows"]
rows = []
for line in git("for-each-ref", "refs/remotes/origin", "--format=%(refname:short) %(objectname) %(committerdate:short)").splitlines():
    ref, sha, date = line.split()
    ahead = int(git("rev-list", "--count", f"{commit}..{sha}"))
    if not ahead or ref in ("origin", "origin/HEAD", "origin/main"):
        continue
    own = set(git("rev-list", f"{commit}..{sha}").split())
    u = sorted(p for p, h in tree(sha).items() if h not in known)
    absent = [p for p in u if p not in base]
    rows.append({"branch": ref.removeprefix("origin/"), "tip": sha, "tip_date": date, "commits_not_in_audited_history": ahead,
                 "blobs_found_only_here": len(u), "paths_absent_on_audited_commit": len(absent),
                 "folders": dict(collections.Counter("/".join(p.split("/")[:2]) for p in absent).most_common(8)),
                 "accepted_runs_tested_only_here": [x["run"] for x in ledger if x["tested_commit"] in own]})
rows.sort(key=lambda r: -r["commits_not_in_audited_history"])
(data / "SIDE_BRANCHES.json").write_text(json.dumps({"audited_commit": commit, "scope": __doc__.split("Usage")[0].strip(), "rows": rows}, indent=1) + "\n")
for r in rows:
    print(r["branch"], r["commits_not_in_audited_history"], r["paths_absent_on_audited_commit"], len(r["accepted_runs_tested_only_here"]))
