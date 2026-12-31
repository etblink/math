#!/usr/bin/env python3
"""Compares the Git blobs of all generator inputs with the trees of the qualified historical candidates (GitHub API, read only). Writes data/provenance.json.

    python3 -I tools/check_provenance.py          # needs an authenticated `gh`"""
import base64, json, re, subprocess
from pathlib import Path
HERE = Path(__file__).resolve().parents[1]; ROOT = HERE.parents[1]
g = {"__file__": str(HERE / "tools/recover_sources.py"), "__name__": "x"}
exec(compile((HERE / "tools/recover_sources.py").read_text(), "recover_sources.py", "exec"), g)
GATES = [("AE", "72dbaf4d13c2e7531c3d0fcf730ba25b4a82a19e", 48380807445, "bytes, shards 0 and 10"), ("AF", "90c67b804b474113efd92390be09d40249dff7ef", None, "bytes, shards 0 and 1"),
         ("AG", "8cdf9bbae927ef4ab047ed8619c004bb835dba92", None, "bytes, shards 2 to 63"), ("AH", "a04b36faf9c696f43cb620297b36e53cc9dc68aa", None, "bytes, paired replay"),
         ("AI", "3331929cfc71c2ba42bd95af544e3828ab009c41", None, "blocks"), ("AJ", "a4926f57e661db6362b0403ca358dde69f2df0a2", 48645709860, "planes"),
         ("AL", "e4311692fda5f1fbe340e07d5f245b02a063c023", 48683264259, "planes, assembled again"), ("AO", "d8f12d699971da0b5de98e159243a5d53ce9d774", 48866477438, "templates"),
         ("AW", "1e6ea81fdd58747ce344c538d9abedc1685a9ada", 49152127487, "groups"), ("AX", "e9102abebd98c922d3729fd04ae69a406c941a10", 49212071198, "plane01"),
         ("BA R2", "0b1416b4c5ae25da68a20d935c40d07586b7cecd", 49600048186, "exchange, shards 0 and 2 to 7"), ("BA R3", "26d7bef48d17b2994848c28d360676773f4f1830", 49647856632, "exchange, shard 1"),
         ("BB", "bdd585d6eff4b428622ca25d7d4e7d0946339c88", 49663197362, "exglobal"), ("BU", "4a9c037c64ef51f481294a94fe4a1f55a459f233", 50520343201, "archive")]
cur = {p: g["blob"]((ROOT / p).read_bytes()) for p in g["INPUTS"]}
out = []
for name, commit, run, what in GATES:
    t = {}
    for d in sorted({str(Path(p).parent) for p in cur}) + [".github/workflows"]:
        c = subprocess.run(["gh", "api", f"repos/etblink/math/git/trees/{commit}:{d.replace('/', '%2F')}"], capture_output=True, text=True)
        if c.returncode: continue
        r = json.loads(c.stdout); assert not r["truncated"], (name, d)
        t.update({f"{d}/{x['path']}": x["sha"] for x in r["tree"]})
    e = {"gate": name, "commit": commit, "run": run, "produced": what, "same": sorted(Path(p).name for p in cur if t.get(p) == cur[p]), "different": {Path(p).name: t[p] for p in cur if p in t and t[p] != cur[p]},
         "not_yet_present": sorted(Path(p).name for p in cur if p not in t), "workflows": {Path(p).name: s for p, s in t.items() if p.startswith(".github/") and f"-fixed52-{name.split()[0].lower()}-" in p and not p.endswith("a-literal-first-jet-strict.yml")}}
    e["commands"] = {}                                                # the generation commands in the tested workflow files, for the record
    for f, b in e["workflows"].items():
        text = base64.b64decode(json.loads(subprocess.check_output(["gh", "api", f"repos/etblink/math/git/blobs/{b}"]))["content"]).decode()
        e["commands"][f] = list(dict.fromkeys(l.strip().replace("research/computational/python-first-20261124/bfss-physical-implication/", "") for l in text.splitlines() if re.search(r"\b(python3|node)\b.*(generate_|qualify_|assemble_|recover_|transfer_)", l)))
    out.append(e); print(name, len(e["same"]), "different", e["different"], "workflows", e["workflows"], flush=True)
(HERE / "data/provenance.json").write_text(json.dumps({"current_blobs": cur, "gates": out}, indent=1) + "\n")
