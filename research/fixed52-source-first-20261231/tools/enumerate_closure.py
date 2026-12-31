#!/usr/bin/env python3
"""Writes data/closure.tsv: the project modules in the import closure of `Fixed52End`, read from the sources alone.

    python3 -I tools/enumerate_closure.py GENERATED [BU_ZIP] [--policy=FILE]

GENERATED  output of recover_sources.py. BU_ZIP: artifact 17327040900, only for its list of object digests. FILE: modules, one per line, that do not compile with warningAsError.
A name is resolved in this order: lean/, then GENERATED, then the unique file X.lean (or BFSSFixed52X.lean) below research/. Two different candidates are an error."""
import hashlib, json, re, sys, zipfile
from collections import defaultdict
from pathlib import Path
HERE = Path(__file__).resolve().parents[1]; ROOT = HERE.parents[1]
pos = [a for a in sys.argv[1:] if not a.startswith("--")]
pol = {l for a in sys.argv if a.startswith("--policy=") for l in Path(a.split("=", 1)[1]).read_text().split()}
G = json.loads((Path(pos[0]) / "manifest.json").read_text())["modules"]
arch = {}
if len(pos) > 1:
    with zipfile.ZipFile(pos[1]) as z:
        arch = {k.removeprefix(".lake/build/lib/lean/").removesuffix(".olean").replace("/", "."): v for k, v in json.loads(z.read("bu-final-hashes.json")).items()}
by = defaultdict(list)
for f in sorted(f for f in (ROOT / "research").rglob("*.lean") if HERE not in f.parents):
    by[f.stem].append(f)


def resolve(m):
    p = ROOT / "lean" / (m.replace(".", "/") + ".lean")
    if p.exists(): return "committed", p, str(p.relative_to(ROOT))
    if m in G: return "generated", Path(pos[0]) / "src" / (m.replace(".", "/") + ".lean"), G[m]["family"]
    if "." in m and not m.startswith("diagnostics."): return None
    b = m.split(".")[-1]
    c = by[b] or by["BFSSFixed52" + b]
    if not c: return None
    assert len({f.read_bytes() for f in c}) == 1, (m, c)
    return "committed", c[0], str(c[0].relative_to(ROOT))


todo, rows, base = ["Fixed52End"], {}, set()
while todo:
    m = todo.pop()
    if m in rows or m in base: continue
    r = resolve(m)
    if r is None:
        base.add(m); continue
    d = r[1].read_bytes()
    rows[m] = (r[0], r[2], "W" if m in pol else "S", hashlib.sha256(d).hexdigest(), arch.get(m, "-"))
    todo += re.findall(r"(?m)^(?:public )?import (\S+)$", re.sub(r"/-.*?-/", "", d.decode(), flags=re.S))
(HERE / "data").mkdir(exist_ok=True)
(HERE / "data/closure.tsv").write_text("module\torigin\tpath\tpolicy\tsource_sha256\tarchived_object_sha256\n" + "".join("\t".join((m, *rows[m])) + "\n" for m in sorted(rows)))
print(len(rows), "modules;", sum(r[0] == "generated" for r in rows.values()), "generated;", sum(r[4] != "-" for r in rows.values()), "archived;", len(base), "names left to the base:", sorted({b.split(".")[0] for b in base}))
