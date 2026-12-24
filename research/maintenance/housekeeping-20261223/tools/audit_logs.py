#!/usr/bin/env python3
"""Re-read every accepted run's own evidence (job log, plus its original ZIP when the repository keeps one): exact commit, `#print axioms` reports, sorry warnings, Lean version, sentinel.

This confirms what CI printed. It does not replay a proof. Usage: audit_logs.py DATA_DIR SCRATCH_DIR
"""
import collections
import hashlib
import io
import json
import re
import subprocess
import sys
import zipfile
from pathlib import Path

data, scratch = Path(sys.argv[1]), Path(sys.argv[2])
rows = json.loads((data / "QUALIFICATION_LEDGER.json").read_text())["rows"]
jobs = json.loads((scratch / "jobs.json").read_text())
OK = {"propext", "Classical.choice", "Quot.sound"}
STAMP = re.compile(r"^\ufeff?\d{4}-\d\d-\d\dT[\d:.]+Z ?", re.M)
ANSI = re.compile(r"\x1b\[[0-9;]*m")
DEP = re.compile(r"'([^'\s]+(?:'(?=[\s\w.])[^'\s]*)*)' depends on axioms:\s*\[([^\]]*)\]")
FREE = re.compile(r"'([^'\n]+)' does not depend on any axioms")
SENT = re.compile(r"\b([A-Z][A-Z0-9_]{8,}_(?:PASS|GREEN|OK|QUALIFIED))\b")
ROOT = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
custody = {r["run"]: r for r in json.loads((data / "ARTIFACT_CUSTODY.json").read_text())["rows"]}


def zip_text(run):
    """Text members of the digest-matched original ZIPs kept for this run, nested ZIPs included."""
    def walk(b):
        t = ""
        with zipfile.ZipFile(io.BytesIO(b)) as z:
            for n in z.namelist():
                m = z.read(n)
                t += walk(m) if n.endswith(".zip") else (m.decode("utf8", "replace") + "\n" if n.endswith((".log", ".txt", ".json")) else "")
        return t
    return "".join(walk((ROOT / p).read_bytes()) for p in custody.get(run, {}).get("kept_zips", []))


out, tot, first = [], collections.Counter(), {}
for x in rows:
    text, digests = "", {}
    for j in jobs[str(x["run"])]:
        p = scratch / f"{x['run']}-{j['job']}.log"
        if p.exists():
            b = p.read_bytes()
            digests[str(j["job"])] = {"sha256": hashlib.sha256(b).hexdigest(), "bytes": len(b), "conclusion": j["conclusion"]}
            text += ANSI.sub("", STAMP.sub("", b.decode("utf8", "replace").replace("\r", ""))) + "\n"
    in_log = len(DEP.findall(text))
    extra = zip_text(x["run"])
    text += ANSI.sub("", extra)
    roots, bad = {}, {}
    for name, ax in DEP.findall(text):
        if re.search(r"[\\+\"\s]", name):  # echoed script text, not a declaration
            continue
        s = {a.strip() for a in ax.split(",") if a.strip()}
        roots[name] = sorted(s)
        if s - OK:
            bad[name] = sorted(s - OK)
    for name in FREE.findall(text):
        if re.search(r"[\\+\"\s]", name):
            continue
        roots.setdefault(name, [])
    r = {"run": x["run"], "receipt": x["receipt"], "jobs": digests, "commit_in_log": x["tested_commit"] in text,
         "axiom_reports": len(roots), "axioms_from": "log" if in_log else "zip" if roots else "neither", "nonstandard_axioms": bad,
         "sorry_warning": bool(re.search(r"declaration uses ['`]sorry['`]", text)),
         "lean": sorted(set(re.findall(r"Lean \(version (\d+\.\d+\.\d+)", text))), "sentinels": sorted(set(SENT.findall(text)))[:12]}
    out.append(r)
    if not bad:
        for n in roots:
            if n not in first or x["run"] < first[n][0]:
                first[n] = (x["run"], x["receipt"])
    tot["axioms only in uninspected artifact or absent"] += not roots
    tot["runs"] += 1
    tot["commit in log"] += r["commit_in_log"]
    tot["with axiom reports"] += bool(roots)
    tot["axiom reports"] += len(roots)
    tot["runs with nonstandard axioms"] += bool(bad)
    tot["runs with sorry warning"] += r["sorry_warning"]
(data / "LOG_AUDIT.json").write_text(json.dumps({"scope": __doc__.split("Usage")[0].strip(), "totals": dict(tot), "rows": out}, indent=0) + "\n")
matched = set(first)
queue = json.loads((data / "SUCCESS_RUNS_WITHOUT_ACCEPTANCE_RECORD.json").read_text())["rows"]
for x in sorted(queue, key=lambda x: x["run"]):
    t = "".join(ANSI.sub("", STAMP.sub("", (scratch / f"{x['run']}-{j['job']}.log").read_text(errors="replace").replace("\r", "")))
                for j in jobs.get(str(x["run"]), None) or [] if j["log"])
    found = [(n, {a.strip() for a in ax.split(",") if a.strip()}) for n, ax in DEP.findall(t)] + [(n, set()) for n in FREE.findall(t)]
    if any(s - OK for _, s in found) or not found:
        continue
    for n, _ in found:
        if n not in first and not re.search(r"[\\+\"\s]", n):
            first[n] = (x["run"], x["cited_by"][0] if x["cited_by"] else "-")
idx = sorted({v[1] for v in first.values()})
with open(data / "QUALIFIED_DECLARATION_INDEX.tsv", "w") as f:
    f.write("# Every declaration whose standard-axiom report appears in a successful run's own evidence, with the EARLIEST such run.\n"
            "# Discovery index, not a status: read the receipt for hypotheses and scope. Regenerate with tools/audit_logs.py.\n"
            "# record = accepted: that run has a matched acceptance record. record = cited: the run succeeded, but only a memo that\n"
            "# cites it was matched, or none (-); establish its acceptance before relying on it.\n"
            "declaration\tfirst_run\treceipt\trecord\n")
    for n, (run, p) in sorted(first.items()):
        f.write(f"{n}\t{run}\t{p}\t{'accepted' if n in matched else 'cited'}\n")
print("distinct declarations", len(first), "from accepted runs", len(matched), "receipts", len(idx))
print(dict(tot))
for r in out:
    if r["nonstandard_axioms"] or r["sorry_warning"] or not r["commit_in_log"]:
        print(r["run"], r["receipt"].split("/")[-1][:70], "commit" if not r["commit_in_log"] else "", r["nonstandard_axioms"] if len(str(r["nonstandard_axioms"])) < 300 else str(r["nonstandard_axioms"])[:300], r["sorry_warning"])
print("no axiom reports in log or kept ZIP:")
for r in out:
    if not r["axiom_reports"]:
        print("  ", r["run"], r["receipt"].split("/")[-1][:90])
