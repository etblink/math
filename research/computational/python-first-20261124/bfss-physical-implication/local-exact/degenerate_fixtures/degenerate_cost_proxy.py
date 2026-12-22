"""Cost proxies for O5 evaluation at degenerate fixtures in the Spin(6)-singlet model (evidence C, exact mod p).
For each fixture d: nnz of the model operator Z(d) = sum_a d_a K_aa over the 7 sectors (the per-mat-vec cost
of the S3|S3 pilot design), and the cyclic dimension of the seed under Z(d) (F_p Hankel rank of the moments
B(sbar, Z^n s); a lower bound for the size of any exact reduced representation along the seed orbit).
Reuses precheck_s3s3.py's model construction (both embeddings) unchanged; only d varies. No Lean, no kernel."""
import os, sys, json, time
import numpy as np, scipy.sparse as sp
here = os.path.dirname(os.path.abspath(__file__)); pilot = os.path.join(here, '..', 's3s3_kernel_pilot')
src = open(os.path.join(pilot, 'precheck_s3s3.py')).read()
head = src[:src.index('# exact Z(1,2,3) on the model')]
ns0 = {'__file__': os.path.join(pilot, 'precheck_s3s3.py'), '__name__': 'pc'}
t0 = time.time(); exec(compile(head, 'precheck_head', 'exec'), ns0); print('model built', round(time.time() - t0), 's', flush=True)
ns, s, sb, P_, I_P = ns0['ns'], ns0['s'], ns0['sb'], ns0['P_'], ns0['I_P']
perm, sign, h_of, lam_op, sym_apply = ns['perm'], ns['sign'], ns['h_of'], ns['lam_op'], ns['sym_apply']
import math
from collections import Counter
def Kint(a, i):
    A = np.zeros((48, 48), dtype=object)
    for bb in range(16): A[16*((a+1)%3) + bb, 16*((a+2)%3) + perm[i][bb]] = sign[i][bb]
    return A
HA = [h_of(Kint(a, a)) for a in range(3)]
def wt(m): return math.prod(math.factorial(c) for c in Counter(m).values())
def rank_mod(M):
    M = [row[:] for row in M]; rk = 0
    for c in range(len(M[0])):
        piv = next((i for i in range(rk, len(M)) if M[i][c] % P_), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]; inv = pow(M[rk][c], P_ - 2, P_); M[rk] = [x * inv % P_ for x in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c]:
                f = M[i][c]; M[i] = [(a - f * b) % P_ for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk
FIX = [(0,0,1), (0,1,1), (1,1,1), (0,1,2), (1,1,2), (1,2,2), (1,2,3), (1,3,4)]
NMAX = int(os.environ.get('NMAX', 160))
out = {'prime': P_, 'moments_up_to': 2 * NMAX, 'fixtures': {}}
for d in FIX:
    t1 = time.time()
    h = [[sum(d[a] * I_P * HA[a][l][lp] for a in range(3)) % P_ for lp in range(6)] for l in range(6)]
    mats, nnz = [], 0
    for k in range(7):
        basis = ns['model_kernels'][k][0]; idx = {m: n for n, m in enumerate(basis)}; Lm = lam_op(h, k); nb = len(basis)
        r, c, vh, vl = [], [], [], []
        for cidx in range(nb):
            for rr, v in sym_apply(Lm, k, basis, idx, {cidx: 1}).items():
                v %= P_
                if v: r.append(int(rr)); c.append(cidx); vh.append(v >> 16); vl.append(v & 65535)
        nnz += len(r)
        Ah = sp.csr_matrix((np.array(vh, np.int64), (r, c)), shape=(nb, nb)); Al = sp.csr_matrix((np.array(vl, np.int64), (r, c)), shape=(nb, nb))
        sk = np.array([s.get((k, j), 0) for j in range(nb)], np.int64); sbk = np.array([sb.get((k, j), 0) for j in range(nb)], np.int64)
        wk = np.array([wt(basis[j]) % P_ for j in range(nb)], np.int64)
        mats.append((Ah, Al, sk, (wk * sbk) % P_))
    mom = [0] * (2 * NMAX + 1)
    for Ah, Al, y, wsb in mats:
        y = y.copy()
        for n_ in range(2 * NMAX + 1):
            mom[n_] = (mom[n_] + int(np.sum((wsb * y) % P_) % P_)) % P_
            if n_ < 2 * NMAX: y = (((Ah @ y) % P_) * 65536 + (Al @ y)) % P_
    ranks = {N: rank_mod([[mom[i + j] for j in range(N)] for i in range(N)]) for N in (NMAX - 1, NMAX)}
    cyc = ranks[NMAX] if ranks[NMAX] < NMAX else None
    out['fixtures'][''.join(map(str, d))] = {'nnz_Z': nnz, 'hankel_rank': ranks, 'cyclic_dimension': cyc if cyc is not None else f'>= {NMAX}',
                                             'seconds': round(time.time() - t1)}
    print(d, out['fixtures'][''.join(map(str, d))], flush=True)
    json.dump(out, open(os.path.join(here, 'degenerate_cost_proxy.json'), 'w'), indent=1)
