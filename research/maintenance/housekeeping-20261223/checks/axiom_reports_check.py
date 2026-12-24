#!/usr/bin/env python3
"""Read the axiom reports inside the preserved ZIPs of FIXED52-BV, BW, BX, BY and W0C2B3. Run with python3 -I from a full clone. Reads only."""
import collections
import hashlib
import json
import re
import subprocess
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
PI = ROOT / "research/computational/python-first-20261124/bfss-physical-implication"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
GATES = [("bv", "fixed52_bv_run_50566577644", "5925a6898725aace427e45ec381ba4a39b508d40b8a8af04b95c1fc2650beb73"),
         ("bw", "fixed52_bw_run_50716249847", "7db5b8025dbe67da90ee083d1963a4e9f1631cb98a0debb5dc149a2e03c00ae9"),
         ("bx", "fixed52_bx_run_50978201610", "d4a462be175f232e7a03c78d6cbfa551e8fcf08d5704f8e4cfe0c1955af36323"),
         ("by", "fixed52_by_run_51232966025", "a8f1aeda8542da3cd81bc9c0b00c0f93002189b3c0992d40df4935f7960b44b6"),
         ("w0c2b3", "w0c2b3_run_51220489437", "b30262511428d25795b7fda106efca3eedae2145f5cfa0044ede61aabfaf127e")]
local = "".join((PI / p).read_text() for p in ("fixed52_bw_local_full_replay_receipt_2026_12_20.json",
        "local-exact/candidates/BFSSFixed52AuxMarginEndpoint.receipt.json", "local-exact/native_uniqueness/by_local_rehearsal_receipt.json"))


def blobs(commit):
    out = subprocess.run(["git", "-C", str(ROOT), "ls-tree", "-r", commit], capture_output=True, text=True, check=True).stdout
    found = collections.defaultdict(set)
    for line in out.splitlines():
        meta, path = line.split("\t")
        found[Path(path).name].add(meta.split()[2])
    return found


for tag, folder, digest in GATES:
    path = next((PI / folder).glob("bfss-*-receipt-*.zip"))
    z = zipfile.ZipFile(path)
    text = lambda n: z.read(n).decode(errors="replace")
    summary, pins, sha = json.loads(text(f"{tag}-summary.json")), json.loads(text(f"{tag}-pins.json")), text("tested-sha.txt").strip()
    modules = summary.get("modules") or {summary["module"]: summary}
    segments = summary.get("segments", {})
    listed = dict(summary.get("roots", {}))
    for m in [*modules.values(), *segments.values()]:
        listed.update(m.get("roots", {}))
    raw, problems = {}, []
    for m in modules:
        log = text(f"logs/{m}.compile.log")
        raw.update({a: [x.strip() for x in b.split(",")] for a, b in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)})
        if re.search(r"error:|sorry", log) or f"replaying {m}" not in text(f"logs/{m}.replay.log"):
            problems.append(m)
    pinned = pins["core"] + pins["tail"] if tag == "by" else pins.get("modules") or [pins["module"]]
    tested, now = blobs(sha), blobs("HEAD")
    keys = pins.get("key_roots") or summary["key_roots"]
    keys = keys if isinstance(keys, list) else [q for v in keys.values() for q in v]
    checks = {"digest": hashlib.sha256(path.read_bytes()).hexdigest() == digest, "crc": z.testzip() is None,
              "raw reports standard": all(set(v) <= STANDARD for v in raw.values()), "summary standard": all(set(v) <= STANDARD for v in listed.values()),
              "raw equals summary": all(sorted(raw[a]) == sorted(listed.get(a, ["?"])) for a in raw) and set(listed) - set(raw) == {a for s in segments.values() for a in s["roots"]},
              "key roots reported": all(q in raw for q in keys), "logs clean and replayed": not problems,
              "sources at tested commit": all(b in tested[f"{m}.lean"] for m, b in pinned if b), "sources unchanged since": all(b in now[f"{m}.lean"] for m, b in pinned if b),
              "oleans equal local": all(m["olean_sha256"] in local for m in [*modules.values(), *segments.values()])}
    print(tag.upper(), sha[:9], "| modules", len(modules), "segments", len(segments), "| raw reports", len(raw), "| key roots", len(keys), "|", "ALL OK" if all(checks.values()) else [k for k, v in checks.items() if not v])
