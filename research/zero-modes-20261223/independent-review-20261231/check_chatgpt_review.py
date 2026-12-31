"""Reproduce the finite part of the independent ChatGPT R1 review.

Run from any directory: python path/to/check_chatgpt_review.py
Requires Python and NumPy. This checks integer Clifford identities and their
literal source correspondence; it does not establish the analytic/domain steps.
"""
from pathlib import Path
import hashlib
import re
import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
original = (HERE / "CHATGPT_REPORT_ORIGINAL.txt").read_bytes()
assert hashlib.sha256(original).hexdigest() == (
    "05549f704db38910bc820ea0a34258a946d8063cc919339285881803ed757a86"
)
report = original.decode("utf-8")
script = report.split("```python\n", 1)[1].split("```", 1)[0]
ns = {}
exec(compile(script, "independent_chatgpt_r1.py", "exec"), ns)

gamma_path = ROOT / "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2RealGammaProbe.lean"
raw = gamma_path.read_bytes()
assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == (
    "b9b8192055c70f0d001d7982669b9823c55562ed"
)
src = raw.decode("utf-8")

def table(name):
    part = src.split("private def " + name + " :", 1)[1].split("/--", 1)[0]
    rows = re.findall(r"\|\s*\d+\s*=>\s*!\[([^\]]*)\]", part)
    return np.array([[int(z) for z in row.split(",")] for row in rows], dtype=np.int64)

p, sign = table("perm"), table("sign")
assert p.shape == sign.shape == (9, 16)
G = np.zeros((9, 16, 16), dtype=np.int64)
for i in range(9):
    G[i, np.arange(16), p[i]] = sign[i]
assert np.array_equal(G, ns["g"])
print("All 2304 literal gamma entries match.")
u, c, planes, pairs = ns["w"], ns["c"], ns["planes"], ns["pairs"]

def coefficients(v):
    assert v @ v == 4
    assert all(c(v, *p) == 0 for p in pairs if p not in planes)
    return [int(c(v, *p) // 4) for p in planes]

assert coefficients(G[0] @ G[2] @ u) == coefficients(G[0] @ u) == [2, 1, 1, 1]
assert np.array_equal(G[0] @ G[3] @ u, -G[5] @ G[7] @ u)
assert coefficients(G[0] @ G[3] @ u) == [-2, 1, -1, -1]
assert coefficients(G[0] @ G[5] @ u) == [-2, -1, 1, -1]
assert coefficients(G[0] @ G[7] @ u) == [-2, -1, -1, 1]
print("Auxiliary coefficients and the block-rotation relation match.")
print("Finite checks only; no Lean run.")
