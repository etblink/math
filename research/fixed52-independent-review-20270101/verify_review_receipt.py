#!/usr/bin/env python3
"""Reconcile supplied reviewer tables/log against the pinned author's tables.
Run with review evidence extracted, author tables obtained from pinned commit.
No Lean execution; this checks evidence consistency, not proof validity.
"""
import argparse, csv, hashlib, json
from collections import Counter
from pathlib import Path

def rows(path, key="module"):
    with path.open() as f:
        rr = list(csv.DictReader(f, delimiter="\t"))
    ans = {r[key]: r for r in rr}
    assert len(ans) == len(rr), f"duplicate keys in {path}"
    return ans

def digest(entries):
    return hashlib.sha256("".join(f"{entries[m]}  {m}\n" for m in sorted(entries)).encode()).hexdigest()

def main():
    p = argparse.ArgumentParser()
    for name in ("evidence", "review_receipt", "author_closure", "author_measured", "author_receipt"):
        p.add_argument(name, type=Path)
    a = p.parse_args()
    r, ar = json.loads(a.review_receipt.read_text()), json.loads(a.author_receipt.read_text())
    t, c, m = rows(a.evidence/"modules.tsv"), rows(a.author_closure), rows(a.author_measured)
    assert set(t) == set(c) == set(m)
    assert len(t) == r["sources"]["project"] == ar["modules"]["project"] == 7328
    for name, row in t.items():
        assert row["source_sha256_verified"] == c[name]["source_sha256"]
        assert row["origin"] == c[name]["origin"]
        assert row["policy"] == c[name]["policy"]
        assert row["author_object_sha256"] == m[name]["object_sha256"]
    source = digest({n:x["source_sha256_verified"] for n,x in t.items()})
    author = digest({n:x["object_sha256"] for n,x in m.items()})
    assert source == r["sources"]["source_list_sha256"] == ar["source_list_sha256"]
    assert author == ar["object_list_sha256"]
    base = {}
    for line in (a.evidence/"base_objects.tsv").read_text().splitlines():
        n, h = line.split("\t")
        assert n not in base
        base[n] = h
    bd = digest(base)
    assert bd == r["base_object_list_sha256"] == ar["base_object_list_sha256"]
    assert len(base) == r["base_objects"] == 10744
    built = {n:x["reviewer_object_sha256"] for n,x in t.items() if x["reviewer_object_sha256"] != "NOT_BUILT"}
    checked = {n for n,x in t.items() if x["leanchecker_exit0"] == "yes"}
    assert set(built) == checked
    assert all(h == m[n]["object_sha256"] and t[n]["equal"]=="True" for n,h in built.items())
    assert all(t[n]["leanchecker_exit0"]=="NOT_CHECKED" and t[n]["equal"]=="-" for n in set(t)-checked)
    assert len(built)==r["build"]["done"]==r["leanchecker"]["exit_0"]==913
    assert digest(built)==r["object_list_sha256_partial"]==r["same_modules_author_list_sha256"]
    logs = {"build":{},"check":{}}
    for line in (a.evidence/"replay_log.jsonl").read_text().splitlines():
        x = json.loads(line); table=logs[x["phase"]]; n=x["module"]
        assert n not in table; table[n]=x
    assert set(logs["build"]) == set(logs["check"]) == checked
    for n,h in built.items():
        assert logs["build"][n]["object"] == logs["check"][n]["object"] == h
        assert logs["build"][n]["key"] == logs["check"][n]["key"]
        assert logs["build"][n]["policy"] == t[n]["policy"]
        assert str(logs["build"][n]["seconds"]) == t[n]["build_s"]
        assert str(logs["check"][n]["seconds"]) == t[n]["check_s"]
        assert str(logs["build"][n]["mb"]) == t[n]["build_mb"]
        assert str(logs["check"][n]["mb"]) == t[n]["check_mb"]
    archives = {n for n in built if c[n]["archived_object_sha256"] != "-"}
    assert len(archives)==r["build"]["archived_objects_compared"]==266
    assert all(c[n]["archived_object_sha256"]==built[n] for n in archives)
    exc = sorted(n for n,x in t.items() if x["policy"]=="W")
    assert exc == sorted(r["compiled_without_warningAsError"]) == sorted(ar["compiled_without_warningAsError"])
    family = {n for n in t if "Fixed52Generated" in n}
    assert len(family)==4864 and len(family&checked)==216
    assert "Fixed52End" not in built and "Fixed52End" in t
    origins = Counter(x["origin"] for x in t.values())
    assert dict(origins)=={"committed":1221,"generated":6107}
    print(json.dumps({"audit":"PASS: recorded evidence consistency only","candidate":r["commit"],"project_sources":len(t),
       "source_digest":source,"author_full_object_digest":author,"base_objects":len(base),"base_digest":bd,
       "reviewer_build_and_check_log_pairs":len(checked),"partial_object_digest":digest(built),
       "archived_objects_matched_by_reviewer":len(archives),"remaining":len(t)-len(checked),
       "remaining_fixed52generated":len(family-checked),"root_built":False,
       "warning_exceptions":exc,"author_checker_count":ar["leanchecker_exit_0"],
       "qualification_changed":False},indent=2))

if __name__=="__main__":
    main()
