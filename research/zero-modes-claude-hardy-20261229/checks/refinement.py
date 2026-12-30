"""Exact check: refining the three groups of the charge index cannot lower the constant when the spatial moments are isotropic.

    python3 -I refinement.py REPO_ROOT

Uses the pinned gamma source through the existing reader. With C_k = 112 x the literal coefficient of x_k, the matrix  sum_k C_k C_k^T
(the row moments of tau for isotropic moments) is a scalar on each group: so each row in a group has the same share q_g/d_g, and
Cauchy-Schwarz over a finer orthogonal partition gives the same sum. Integer arithmetic, no floating point."""
import json, subprocess, sys
from pathlib import Path
import numpy as np
root = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(root / "research/multiplets-20261227/checks"))
from anchor_chiral_basis import matrices
g = matrices(subprocess.run(["git", "cat-file", "blob", "b9b8192055c70f0d001d7982669b9823c55562ed"], cwd=root, capture_output=True, check=True).stdout)
I = np.eye(16, dtype=np.int64)
pl = [(0, 1), (2, 3), (4, 5), (6, 7)]
D = sum(g[i] @ g[j] for i, j in pl); B = -D @ D
P = [3 * (B - 4 * I) @ (B - 16 * I), 4 * B @ (16 * I - B), B @ (B - 4 * I)]            # 192 x the projections
def coefficient(k):
    return sum(7 * g[j] if k == i else -7 * g[i] if k == j else 2 * g[k] @ g[i] @ g[j] for i, j in pl)
C = [coefficient(k) for k in range(9)]
G = sum(c @ c.T for c in C)
out = []
for p, d, (a, b) in zip(P, (6, 8, 2), ((486, 0), (488, 128), (2, 128))):
    s = 8 * a + b                                    # trace in the group
    assert np.trace(p @ G) == 192 * s and s % d == 0
    assert np.array_equal(p @ G, (s // d) * p), "scalar on the group"
    out.append({"rank": d, "trace": s, "scalar": s // d})
assert not np.array_equal(G, G[0, 0] * I)             # not scalar on the whole index: the partition does gain
print(json.dumps({"row_moments": out}, indent=1))
