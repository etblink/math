#!/usr/bin/env python3
"""Import-level reuse and exact-statement duplication across the BFSS Lean sources at one commit.

A module with no downstream proof consumer is *terminal*. That is a prompt for review, not a defect: a goal theorem is terminal too.
Usage: reuse_graph.py COMMIT DATA_DIR
"""
import collections
import json
import re
import subprocess
import sys
from pathlib import Path

commit, data = sys.argv[1], Path(sys.argv[2])
ROOT = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
paths = [p for p in subprocess.check_output(["git", "ls-tree", "-r", "--name-only", commit, "--",
         "lean/OAI/MathematicalPhysics/BFSS", "lean/diagnostics", "research", "contributions"], cwd=ROOT, text=True).split("\n") if p.endswith(".lean")]
raw = subprocess.run(["git", "cat-file", "--batch"], cwd=ROOT, input="".join(f"{commit}:{p}\n" for p in paths).encode(), capture_output=True, check=True).stdout
src, off = {}, 0
for p in paths:
    end = raw.index(b"\n", off)
    n = int(raw[off:end].split()[2])
    src[p] = raw[end + 1:end + 1 + n].decode("utf8", "replace")
    off = end + 2 + n


def module(p):
    return p[5:-5].replace("/", ".") if p.startswith("lean/") else Path(p).stem


by_mod = collections.defaultdict(list)
for p in paths:
    by_mod[module(p)].append(p)
AUDIT = re.compile(r"Audit|Consumer|Diagnostic|diagnostics/", re.I)
imports, users = {}, collections.defaultdict(set)
for p, t in src.items():
    imports[p] = re.findall(r"^(?:public )?import\s+(\S+)", t, re.M)
    for m in imports[p]:
        for q in by_mod.get(m, []):
            users[q].add(p)

DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:protected |noncomputable )*(theorem|lemma)\s+(\S+)((?:.|\n)*?):=", re.M)
stmts, count = collections.defaultdict(list), collections.Counter()
for p, t in src.items():
    clean = re.sub(r"/-(?:.|\n)*?-/|--[^\n]*", "", t)
    for _, name, body in DECL.findall(clean):
        count[p] += 1
        norm = re.sub(r"\s+", " ", body).strip()
        if len(norm) > 60:
            stmts[norm].append((p, name))
dups = []
for norm, hits in stmts.items():
    fs = sorted({p for p, _ in hits if not AUDIT.search(p)})
    if len(fs) > 1:
        dups.append({"statement": norm[:400], "at": [{"path": p, "name": n} for p, n in hits if p in fs]})

mine = [p for p in paths if "/Contrib/Kotler/" in p or p.startswith(("research/", "contributions/"))]
rows = []
for p in mine:
    if AUDIT.search(p):
        continue
    direct = users[p]
    proof = sorted(q for q in direct if not AUDIT.search(q))
    rows.append({"path": p, "theorems": count[p], "proof_consumers": len(proof), "audit_consumers": len(direct) - len(proof),
                 "sample_consumers": proof[:3]})
term = [r for r in rows if r["proof_consumers"] == 0]
(data / "REUSE_GRAPH.json").write_text(json.dumps({"commit": commit, "scope": __doc__.split("Usage")[0].strip(),
    "modules": len(rows), "terminal_modules": len(term), "rows": rows}, indent=0) + "\n")
(data / "DUPLICATE_STATEMENTS.json").write_text(json.dumps({"commit": commit,
    "scope": "Identical normalised theorem text in more than one non-audit file. Local variables and open namespaces are not resolved, so equal text need not mean equal type.",
    "rows": dups}, indent=1) + "\n")
print("modules", len(rows), "terminal", len(term), "duplicate statements", len(dups))
