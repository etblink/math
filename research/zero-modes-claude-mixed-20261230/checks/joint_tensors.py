"""Compare the tensors proved in Lean with the digests of the Project Lead's joint certificate.

    LEAN_PATH=... lean checks/ExportTensors.lean > tensors.txt ; python3 checks/joint_tensors.py tensors.txt

Reads triangle-mixed-20261230/joint_probe.json. For each of the 18 representatives the 20 rows (seed, ten coefficients of Phi, nine of H3)
are the array whose SHA-256 the Lead recorded; the seed row is den times the tensor of the seed certificate. Exact integers, nothing is fitted.
"""
import hashlib, json, sys
from pathlib import Path
import numpy as np
J = json.loads((Path(__file__).resolve().parents[2] / "zero-modes-20261223/triangle-mixed-20261230/joint_probe.json").read_text())
# number in the Lean list -> name in the Lead's file
NAME = ["0_0_0", "0_4_0", "0_4_1", "0_4_2", "0_4_3", "0_4_4", "0_8_0", "1_1_0", "1_1_1", "2_2_0", "2_2_1", "2_2_2", "2_4_0", "2_4_1", "3_3_0", "3_3_1", "4_4_0", "4_4_1"]
row = {}
for l in Path(sys.argv[1]).read_text().splitlines():
    w = l.replace("info: ", " ").split()
    w = w[[i for i, x in enumerate(w) if x in ("S", "Phi", "H3")][0]:] if any(x in ("S", "Phi", "H3") for x in w[:3]) else []
    if w:
        row[w[0], w[1], int(w[2])] = [int(x) for x in w[3:]]
out = {}
for r, n in enumerate(NAME):
    d = J["representatives"][n]
    a = np.array([row[f, m, r] for f, m in J["fields"]], dtype=np.int64)
    a[0] *= d["den"]
    out[n] = {"entries": a.shape[1], "nonzero": int(np.count_nonzero(a)), "sha256": hashlib.sha256(a.astype("<i8").tobytes()).hexdigest()}
    assert out[n]["sha256"] == d["sha256"] and out[n]["nonzero"] == d["nonzero"], n
assert sum(v["entries"] for v in out.values()) == J["joint_dimension_sum"] and sum(v["nonzero"] for v in out.values()) == J["joint_total_nonzero_entries"]
print(json.dumps({"representatives_equal": len(out), "fields": len(J["fields"]), "entries": J["joint_dimension_sum"] * len(J["fields"]), "nonzero": J["joint_total_nonzero_entries"], "sha256": {n: v["sha256"] for n, v in out.items()}}, indent=1))
