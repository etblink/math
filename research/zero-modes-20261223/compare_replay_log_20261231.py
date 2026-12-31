"""Cross-check the strict replay accounting at 117be56c. No Lean invocation.
python -I compare_replay_log_20261231.py path/to/data/closure.tsv OUT
OUT must contain log.jsonl, receipt.json and closure_rows.tsv. This checks
internal consistency, not provenance, toolchain integrity or proof validity.
"""
import csv
import hashlib
import json
from pathlib import Path
import re
import sys


def require(test, detail):
    if not test:
        raise ValueError(detail)


def digest(mapping):
    return hashlib.sha256("".join(f"{mapping[m]}  {m}\n" for m in sorted(mapping)).encode()).hexdigest()


def compare(table, events, lines, receipt):
    builds, checks = {}, {}
    for i, event in enumerate(events):
        m = event["module"]
        require(m in table, m)
        group = {"build": builds, "check": checks}[event["phase"]]
        group[m] = (i, event)
    require(builds.keys() == checks.keys() == table.keys(), "missing event")
    objects = {}
    for m, row in table.items():
        i, b = builds[m]
        j, c = checks[m]
        require(i < j, "check predates final build " + m)
        require(b["policy"] == row["policy"] == "S" and b["warnings"] == 0, "policy " + m)
        for k in ["key", "object"]:
            require(re.fullmatch("[0-9a-f]{64}", b[k]) and b[k] == c[k], k + " " + m)
        objects[m] = b["object"]
    *rows, last = [line.split("\t") for line in lines]
    hits = {m: int(count) for m, size, count, imports in rows}
    require(len(hits) == len(rows) and table.keys() <= hits.keys(), "closure")
    require(hits["Fixed52End"] > 0 and all(n >= 0 for n in hits.values()), "root")
    require(last[0] == "AXIOMS" and int(last[1]) == sum(hits.values()), "constant count")
    require(sorted(last[2].split()) == ["Classical.choice", "Quot.sound", "propext"], "axioms")
    expected = dict(root="FCP.Fixed52End.fixed52_nonzero_kernel",
                    status="LOCAL_SOURCE_FIRST_NOT_QUALIFIED", leanchecker_exit_0=len(table),
                    compiled_without_warningAsError=[], constants_reached=sum(hits.values()),
                    axioms_reached=sorted(last[2].split()),
                    source_list_sha256=digest({m: r["source_sha256"] for m, r in table.items()}),
                    object_list_sha256=digest(objects))
    for k, v in expected.items():
        require(receipt[k] == v, k)
    gen = sum(r["origin"] == "generated" for r in table.values())
    counts = dict(project=len(table), base=len(hits)-len(table), generated=gen,
                  committed=len(table)-gen,
                  project_with_a_reached_constant=sum(hits[m] > 0 for m in table))
    for k, v in counts.items():
        require(receipt["modules"][k] == v, k)
    arch = {m: r["archived_object_sha256"] for m, r in table.items()
            if r["archived_object_sha256"] not in ("-", "")}
    diffs = sorted(m for m in arch if objects[m] != arch[m])
    require(receipt["archived_objects_compared"] == len(arch) and
            sorted(receipt["archived_objects_different"]) == diffs, "archived comparison")
    return dict(counts, differing_archive_objects=len(diffs), scope="log consistency only")


if __name__ == "__main__":
    src, out = map(Path, sys.argv[1:])
    require(hashlib.sha256(src.read_bytes()).hexdigest() ==
            "15e13e90d5726b835a13354d0b080b7fb97d45dc9f82f704a4ff3eb88a4e9d91", "table pin")
    with src.open() as f:
        table = {r["module"]: r for r in csv.DictReader(f, delimiter="\t")}
    with (out / "log.jsonl").open() as f:
        print(json.dumps(compare(table, map(json.loads, f),
                         (out / "closure_rows.tsv").read_text().splitlines(),
                         json.loads((out / "receipt.json").read_bytes())), indent=2))
