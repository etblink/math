"""Exact lower bound for the cyclic dimension of the seed under Z(1,2,3) in the singlet model (evidence C, exact mod p).
H_ij = B(sbar, Z^(i+j) s) is the F_p image (up to the two null-vector scales) of the Krylov Gram <Z^i s, Z^j s>, whose
rank over C equals the cyclic dimension. rank_Fp(H) <= rank over C, so rank_Fp(H) = r gives cyclic dimension >= r.
Upper bound 151 (independent review, exact): the candidate eigenvalue count from det(t - H6) = (cubic)^2.
Uses the exact per-sector data of precheck_s3s3.py ($TMPDIR/s3s3_pilot_sectors.pkl)."""
import os, json, pickle, numpy as np, scipy.sparse as sp
D = pickle.load(open(os.path.join(os.environ.get("TMPDIR", "/tmp"), "s3s3_pilot_sectors.pkl"), "rb")); P = D["prime"]
mats = []
for k, S in D["sectors"].items():
    n = len(S["s"]); r, c, vh, vl = [], [], [], []
    for i, row in enumerate(S["rows"]):
        for j, v in row: r.append(i); c.append(j); vh.append(v >> 16); vl.append(v & 65535)
    Ah = sp.csr_matrix((np.array(vh, np.int64), (r, c)), shape=(n, n)); Al = sp.csr_matrix((np.array(vl, np.int64), (r, c)), shape=(n, n))
    mats.append((Ah, Al, np.array(S["s"], np.int64), np.array(S["sbar"], np.int64), np.array(S["w"], np.int64)))
NMAX = 2 * 152
mom = [0] * (NMAX + 1)
for Ah, Al, s, sb, w in mats:
    y = s.copy(); wsb = (w * sb) % P
    for n_ in range(NMAX + 1):
        mom[n_] = (mom[n_] + int(np.sum((wsb * y) % P) % P)) % P
        if n_ < NMAX:
            y = (((Ah @ y) % P) * 65536 + (Al @ y)) % P
def rank_mod(M):
    M = [row[:] for row in M]; rk = 0; ncol = len(M[0])
    for c in range(ncol):
        piv = next((i for i in range(rk, len(M)) if M[i][c] % P), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]; inv = pow(M[rk][c], P - 2, P)
        M[rk] = [x * inv % P for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c]:
                f = M[i][c]; M[i] = [(a - f * b) % P for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk
res = {"fixture": "123", "prime": P}
for N in (150, 151, 152):
    H = [[mom[i + j] for j in range(N)] for i in range(N)]; res[f"rank_Fp_hankel_{N}"] = rank_mod(H)
print(res, flush=True)
json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "hankel_rank_123_result.json"), "w"), indent=1)
