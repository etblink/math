"""Read-only SEC1 receipt reconciliation, offline with archived inputs.
Python 3.12, standard library only. See README.md for pinned input paths.
This does not run Lean or verify the inherited replay ancestry.
"""
import argparse
import collections
import hashlib
import json
from pathlib import Path
import re
import zipfile

TESTED = "6e3d86f95d620e869c58d1ec48b11ed7c3f5a68e"
ARCHIVE = "4eb9d7387dfa77a58d8b88e71e056ed5c4084677"
FILES = {
    "receipt.zip": "4c68a9c0ea8d580a8102653e38ecb7dfccb73f1e57b91857033b68fa6de35db2",
    "job.log": "f7b13bd808b172e835e7ca79d4b577a89b939821c502f789d0b27eaabe9eef07",
    "local.json": "5a576bd4f3a40fb629e01a135f28a5e9cebed28d2df4d6cd6ab5c54ddb2f7a87",
}
CONTROLS = ["even_without_zero", "finitely_many_odd_levels", "same_weight_orthogonal", "irreducible_without_nonzero"]
ROOTS = ["FCP.OddSpace.space_bound", "FCP.OddSpectrum.odd_positive", "FCP.OddSpectrum.odd_spectrum",
         "FCP.Sector.K_odd", "FCP.Sector.K_orthogonal", "FCP.OddTarget.target"]

def check(directory):
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    for name, expected in FILES.items():
        assert hashlib.sha256((directory/name).read_bytes()).hexdigest() == expected, name
    log = (directory/"job.log").read_text(encoding="utf-8")
    events = [line.split("Z ", 1)[1] for line in log.splitlines() if "Z " in line]
    with zipfile.ZipFile(directory/"receipt.zip") as z:
        assert z.testzip() is None and len(set(z.namelist())) == len(z.namelist())
        assert z.read("tested-sha.txt").decode().strip() == TESTED
        assert z.read("result.txt").strip() == b"BFSS_SEC1_STRICT_PASS"
        ident = dict(line.split("=", 1) for line in z.read("workflow-identity.txt").decode().splitlines())
        assert ident == {"workflow_sha": TESTED, "workflow_ref": "etblink/math/.github/workflows/bfss-sec1-sectors-strict.yml@refs/heads/main"}
        pins = json.loads(z.read("sec1-pins.json"))
        summary = json.loads(z.read("sec1-summary.json"))
        local = json.loads((directory/"local.json").read_bytes())
        mods = summary["modules"]
        names = [m for m, d, b in pins["modules"]]
        assert len(names) == 168 and len(set(names)) == 168
        assert set(mods) == set(local["modules"]) == set(names)
        roots = summary["roots"]
        assert len(roots) == 572 and roots == local["roots"]
        assert all(set(a) == {"propext", "Classical.choice", "Quot.sound"} and len(a) == 3 for a in roots.values())
        assert set(ROOTS) <= set(roots)
        for name, _, blob in pins["modules"]:
            m, l = mods[name], local["modules"][name]
            assert m["source_blob"] == l["source_blob"] == blob
            assert m["olean_sha256"] == l["olean_sha256"]
            assert bool(re.fullmatch(r"[0-9a-f]{64}", m["olean_sha256"]))
            assert (f"logs/{name}.replay.log" in z.namelist()) == (m["replay"] == "own")
        counts = collections.Counter(m["replay"] for m in mods.values())
        assert counts == {"own": 17, "inherited from run 51972620608": 106, "inherited from run 52081288842": 34,
                          "inherited from run 52016781890": 8, "inherited from run 51737189051": 3}
        assert events.count("BFSS_SEC1_STRICT_PASS") == 1
        assert collections.Counter(line.split()[1] for line in events if re.match(r"^MODULE \w+ PASS ", line)) == collections.Counter(names)
        for ctrl in CONTROLS:
            assert events.count(f"CONTROL {ctrl} REJECTED as expected") == 1
            assert z.read(f"logs/Control_{ctrl}.log").count(b"error:") == 1
        return {"archive_commit": ARCHIVE, "tested_commit": TESTED, "input_sha256": FILES,
                "modules": len(names), "axiom_reports": len(roots), "replays": dict(counts),
                "expected_control_rejections": CONTROLS, "common_odd_roots_present": ROOTS,
                "verdict": "PASS", "lean_run": False}

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path, help="directory containing the three pinned inputs")
    print(json.dumps(check(parser.parse_args().inputs), indent=2, sort_keys=True))
