"""How low can the section degree go? Floating-point diagnostic (N), not a bound and not a new trial.

Cost of the native source proof depends on the section degree (fixture count, core powers), while the
radial powers s^k are free. For each support {sections of degree <= D} this evaluates the lowest ratio
A/M over all coefficients, at the Project Lead's fixed widths, using their matrix builder unchanged.
Usage: degree_scan.py LOCAL_EXACT_DIR PARITY_REFINE.py
"""
import hashlib, json, sys
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import minimize_scalar
data, src = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
raw = src.read_bytes()
assert hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest() == '114dc64c15b045a2ba16aded8c25dc44c116db9c'
sys.argv = [sys.argv[0], str(data)]
g = {'__file__': str(src), '__name__': 'support_search'}
exec(compile(raw.decode().split('out=[]\nfor degmax, pairs')[0], str(src), 'exec'), g)
names, deg = g['names'], g['degrees']
def ratio(Q, ids):
    q = {k: v[np.ix_(ids, ids)] for k, v in Q.items()}
    m, U = eigh(q['M']); keep = m > 1e-11; T = U[:, keep] / np.sqrt(m[keep])
    K, L, B = (T.T @ q[k] @ T for k in 'KLB')
    f = lambda z: eigh(K + np.exp(z) * L + np.exp(2 * z) * B, subset_by_index=[0, 0], eigvals_only=True)[0]
    zs = np.linspace(-2, 1, 31); j = int(np.argmin([f(z) for z in zs]))
    return float(minimize_scalar(f, bounds=(zs[max(j - 1, 0)], zs[min(j + 1, 30)]), method='bounded').fun), int(keep.sum())
out = []
for n in (14, 16):
    basis = [(l, k) for l in names for k in range((n - deg[l]) // 2 + 1)]
    P = g['exact_mats'](F(151, 50), F(147, 50), F(29, 20), basis); Q = {k: np.array(v, float) for k, v in P.items()}
    sc = np.sqrt(np.diag(Q['M'])); Q = {k: v / sc[:, None] / sc[None, :] for k, v in Q.items()}
    for D in range(3, 9):
        r, rank = ratio(Q, [i for i, (l, k) in enumerate(basis) if deg[l] <= D])
        out.append(dict(total_degree=n, max_section_degree=D, ratio=r, rank=rank, below_10_23=r < 10 / 23))
        print(json.dumps(out[-1]), flush=True)
