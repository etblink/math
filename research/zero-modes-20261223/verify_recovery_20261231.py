"""Independent source comparison for FIXED52 recovery 117be56c. Python 3.12+.
Usage: python -I verify_recovery_20261231.py RECOVERY_CHECKOUT FRESH_OUTPUT
No Lean or compiled objects. Reads the archive in memory one member at a time.
"""
import collections
import csv
import hashlib
import json
from pathlib import Path
import sys
import tarfile


def require(test, detail):
    if not test:
        raise ValueError(detail)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def digest(mapping):
    return sha("".join(f"{mapping[m]}  {m}\n" for m in sorted(mapping)).encode())


def lean_files(folder):
    return {p.relative_to(folder).as_posix(): p for p in folder.rglob("*.lean")}


def audit(root, fresh):
    d = root / "research/fixed52-source-first-20261231"
    pins = {
        "data/closure.tsv": "15e13e90d5726b835a13354d0b080b7fb97d45dc9f82f704a4ff3eb88a4e9d91",
        "data/generated_sources.tar.xz": "c7f071d0bba7f7c99d3ae6e38ee998606bf508bb567742b1b843b5aa08e98522",
        "data/provenance.json": "7b7809d5c53001f5b120806e8ca827aa9b1fa7dd629facbac78e2f9cf22f78b9",
        "tools/recover_sources.py": "718c0e3c96add6dc0ff31a54bb7b78504d41335e5b5c2e12cfbc99e55a4cdb08",
    }
    for path, wanted in pins.items():
        require(sha((d / path).read_bytes()) == wanted, path)
    with (d / "data/closure.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    table = {r["module"]: r for r in rows}
    require(len(rows) == len(table) == 7328 and "Fixed52End" in table, "table")
    require(all(r["policy"] == "S" for r in rows), "unexpected declared policy")
    inputs = json.loads((d / "data/provenance.json").read_bytes())["current_blobs"]
    for path, blob in inputs.items():
        raw = (root / path).read_bytes()
        require(hashlib.sha1(b"blob %d\0" % len(raw) + raw).hexdigest() == blob, path)
    man = json.loads((fresh / "manifest.json").read_bytes())
    require(man["inputs"] == inputs and len(inputs) == 17, "input set")
    mods = man["modules"]
    paths = {m.replace(".", "/") + ".lean": m for m in mods}
    files = lean_files(fresh / "src")
    require(files.keys() == paths.keys() and len(paths) == len(mods) == 6115, "source set")
    seen, hashes, total = set(), {}, 0
    with tarfile.open(d / "data/generated_sources.tar.xz", "r|xz") as tar:
        for member in tar:
            name = member.name
            require(member.isfile() and name not in seen, name)
            seen.add(name)
            data = tar.extractfile(member).read()
            if name == "manifest.json":
                archived = json.loads(data)
                require(archived["inputs"] == inputs and archived["modules"] == mods, name)
                continue
            require(name.startswith("src/") and name[4:] in paths, name)
            m = paths[name[4:]]
            require(files[name[4:]].read_bytes() == data, "byte mismatch " + m)
            hashes[m] = sha(data)
            total += len(data)
            require(hashes[m] == mods[m]["sha256"] and len(data) == mods[m]["bytes"], m)
    require(seen == {"manifest.json"} | {"src/" + p for p in files}, "archive set")
    generated = {m for m, r in table.items() if r["origin"] == "generated"}
    require(len(generated) == 6107 and generated <= hashes.keys(), "coverage")
    for m in generated:
        require(mods[m]["family"] == table[m]["path"], m)
        require(len(table[m]["archived_object_sha256"]) == 64, m)
    extra = hashes.keys() - table.keys()
    overlap = (hashes.keys() & table.keys()) - generated
    require(len(extra) == 2 and len(overlap) == 6, "overlap")
    for m in hashes.keys() & table.keys():
        require(hashes[m] == table[m]["source_sha256"], m)
    for m in overlap:
        require(sha((root / table[m]["path"]).read_bytes()) == hashes[m], m)
    copies = lean_files(d / "recovered")
    require(len(copies) == 23, "review copies")
    for path, file in copies.items():
        require(file.read_bytes() == files[path].read_bytes(), path)
    return dict(snapshot="117be56c95b2fd33717315295bd58e8445f167de",
                scope="source comparison only", pins=pins, inputs=len(inputs),
                versions={k: [archived[k], man[k]] for k in ("python", "node")},
                fresh_and_pack_equal=len(hashes), source_bytes=total, copies=len(copies),
                generated_in_table=len(generated), committed_also_generated=sorted(overlap),
                outside_table=sorted(extra), table_size=len(table),
                table_sources_without_byte_comparison=len(table)-len(generated)-len(overlap),
                family_counts=collections.Counter(table[m]["path"] for m in generated),
                generated_output_digest=digest(hashes),
                source_list_sha256_from_table=digest({m: r["source_sha256"] for m, r in table.items()}))


if __name__ == "__main__":
    print(json.dumps(audit(Path(sys.argv[1]), Path(sys.argv[2])), sort_keys=True, indent=2))
