"""Variational inquiry on the 16-section span of the frozen FIXED52 trial (evidence C: exact rationals unless
marked float; A for the statements derived from them).
Question: can the existence of a negative direction of Q = 66 A - 25 M be certified without reconstructing all
seven contributing family forms?
Computes, from the pinned frozen reconstruction (same data and assembly as audit_mgf_integral.py):
 (1) exact section matrices A, H, M (16x16, rational) and family matrices F_f;
 (2) exact inertia (Sylvester, rational LDL^T) of 66A - 25M, 66(A + H/16) - 25M, A, M, and of A - tau M for
     rational tau, which certifies bounds on the generalized eigenvalues lambda_1 < lambda_2 of (A, M);
 (3) exact Rayleigh quotient of the frozen witness w = 1;
 (4) minimal-support witnesses: float scan of lambda_min(A_S, M_S) over all 65,535 section subsets S, then an
     exact rational certificate for the best witnesses found (support size, maximal section degree);
 (5) family-by-family definiteness (exact inertia of each F_f), to test whether any form is structurally
     signed and could be bounded instead of computed.
Usage: python3 -I variational_witness.py DATA_DIR"""
import json, sys, itertools, math
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
import numpy as np
HERE = Path(__file__).resolve().parent
SRC = HERE.parent / 'audit_mgf_integral.py'; src = SRC.read_text()
head, sep, _ = src.partition("report={'scope'"); assert sep
old_calc = """ def calc(f,fac=1,tag='scalar',a=left,b=right,shift=(0,0,0),padd=0,which='common'):
  for r in rows(f,a,b):
   e=tuple(i+j for i,j in zip(r['exponents'],shift));p=r['G_power']+padd;co=F(r['coefficient'])*fac
   if which=='mass':B['mass']+=co*moment(w1,w2,e,p,tag)
   elif which=='aux':B['aux']+=co*moment(w1,w2,e,p,tag)
   else:
    B['H']+=co*moment(w1,w2,e,p,tag);B['aux']+=co*moment(w1,w2,(e[0]+1,e[1],e[2]),p,tag)
"""
new_calc = """ def calc(f,fac=1,tag='scalar',a=left,b=right,shift=(0,0,0),padd=0,which='common'):
  for r in rows(f,a,b):
   e=tuple(i+j for i,j in zip(r['exponents'],shift));p=r['G_power']+padd;co=F(r['coefficient'])*fac
   if which=='mass':
    v=co*moment(w1,w2,e,p,tag);B['mass']+=v;FP[f,left,right]['mass']+=v
   elif which=='aux':
    v=co*moment(w1,w2,e,p,tag);B['aux']+=v;FP[f,left,right]['aux']+=v
   else:
    vh=co*moment(w1,w2,e,p,tag);va=co*moment(w1,w2,(e[0]+1,e[1],e[2]),p,tag)
    B['H']+=vh;B['aux']+=va;FP[f,left,right]['H']+=vh;FP[f,left,right]['aux']+=va
"""
assert old_calc in head; head = head.replace(old_calc, new_calc)
DATA = Path(sys.argv[1]).resolve()
g = {'__file__': str(DATA / 'audit_mgf_integral.py'), '__name__': 'vw', 'FP': defaultdict(lambda: defaultdict(F))}
exec(compile(head, str(SRC), 'exec'), g)
FP, blocks = g['FP'], g['blocks']
T = {n: sum(b[n] for b in blocks.values()) for n in ('mass', 'H', 'aux')}
ref = json.loads((SRC.parent / 'audit_mgf_integral.json').read_text())
assert all(T[n] == F(ref['totals'][n]) for n in T)
secs = sorted({l for _, l, _ in FP}); fams = sorted({f for f, _, _ in FP}); idx = {s: i for i, s in enumerate(secs)}; N = len(secs)
def mat(q, fam=None):
    X = [[F(0)] * N for _ in range(N)]
    for (f, l, r), d in FP.items():
        if (fam is None or f == fam) and q in d: X[idx[l]][idx[r]] += d[q]
    return [[(X[i][j] + X[j][i]) / 2 for j in range(N)] for i in range(N)]
A, H, M = mat('aux'), mat('H'), mat('mass')
one = [F(1)] * N
quad = lambda X, w: sum(w[i] * X[i][j] * w[j] for i in range(N) for j in range(N))
assert quad(A, one) == T['aux'] and quad(M, one) == T['mass'] and quad(H, one) == T['H']
def inertia(X):
    """Exact inertia via symmetric Gaussian elimination with 1x1 / 2x2 pivots (Sylvester's law)."""
    X = [row[:] for row in X]; n = len(X); pos = neg = zer = 0; act = list(range(n))
    while act:
        k = next((i for i in act if X[i][i] != 0), None)
        if k is not None:
            p = X[k][k]; pos += p > 0; neg += p < 0; act.remove(k)
            for i in act:
                if X[i][k] != 0:
                    f = X[i][k] / p
                    for j in act: X[i][j] -= f * X[k][j]
            continue
        pair = next(((i, j) for i in act for j in act if i < j and X[i][j] != 0), None)
        if pair is None: zer += len(act); break
        i, j = pair; pos += 1; neg += 1; act.remove(i); act.remove(j)   # 2x2 block [[0,b],[b,0]] has inertia (1,1)
        det = X[i][i] * X[j][j] - X[i][j] * X[j][i]
        for a_ in act:
            ua, va = X[a_][i], X[a_][j]
            ci = (ua * X[j][j] - va * X[j][i]) / det; cj = (va * X[i][i] - ua * X[i][j]) / det
            for b_ in act: X[a_][b_] -= ci * X[i][b_] + cj * X[j][b_]
    return {'positive': int(pos), 'negative': int(neg), 'zero': int(zer)}
lin = lambda a, X, b, Y: [[a * X[i][j] + b * Y[i][j] for j in range(N)] for i in range(N)]
out = {'sections': secs, 'families': fams}
Q = lin(F(66), A, F(-25), M); QH = lin(F(66), [[A[i][j] + H[i][j] / 16 for j in range(N)] for i in range(N)], F(-25), M)
out['inertia'] = {'A': inertia(A), 'H': inertia(H), 'M': inertia(M), '66A-25M': inertia(Q), '66(A+H/16)-25M': inertia(QH)}
out['frozen_witness'] = {'A_over_M_exact': str(T['aux'] / T['mass']), 'A_over_M': float(T['aux'] / T['mass']),
                         'Q(1)/M(1)': float(quad(Q, one) / T['mass'])}
# generalized eigenvalue brackets certified by inertia of A - tau M
Af = np.array([[float(x) for x in r] for r in A]); Mf = np.array([[float(x) for x in r] for r in M])
Lc = np.linalg.cholesky(Mf); Li = np.linalg.inv(Lc); ev = np.linalg.eigvalsh(Li @ Af @ Li.T)
cert = {}
for tau in (F(3744878271, 10 ** 10), F(37448782712, 10 ** 11), F(25, 66), F(45), F(455, 10), F(46)):
    cert[str(tau)] = inertia(lin(F(1), A, -tau, M))
out['eigenvalue_brackets'] = {'float_generalized_eigenvalues': [float(x) for x in ev], 'inertia_of_A_minus_tau_M': cert,
    'reading': 'negative count = number of generalized eigenvalues below tau (M positive definite)'}
# (5) family definiteness
out['family_inertia_aux'] = {f: inertia(mat('aux', f)) for f in fams}
# (4) minimal-support witnesses (float scan), then exact certificates
deg = {s: int(s.split(',')[1]) for s in secs}
best_by_size, best_by_deg = {}, {}
for mask in range(1, 1 << N):
    S = [i for i in range(N) if mask >> i & 1]
    Ms = Mf[np.ix_(S, S)]; As = Af[np.ix_(S, S)]
    try: Ls = np.linalg.cholesky(Ms)
    except np.linalg.LinAlgError: continue
    Lsi = np.linalg.inv(Ls); w_, V = np.linalg.eigh(Lsi @ As @ Lsi.T); lam = float(w_[0])
    k = len(S); md = max(deg[secs[i]] for i in S)
    if k not in best_by_size or lam < best_by_size[k][0]: best_by_size[k] = (lam, S, Lsi.T @ V[:, 0])
    if md not in best_by_deg or lam < best_by_deg[md][0]: best_by_deg[md] = (lam, S, Lsi.T @ V[:, 0])
def exact_witness(S, vec):
    w = [F(0)] * N; scale = max(abs(x) for x in vec)
    for i, x in zip(S, vec): w[i] = F(round(x / scale * 10 ** 9), 10 ** 9)
    a, m = quad(A, w), quad(M, w); return a / m
tgt, CH = F(25, 66), (36 + 8 * math.sqrt(14)) / 25
def rec(d):
    res = {}
    for key, (lam, S, vec) in sorted(d.items()):
        q = exact_witness(S, vec)
        res[str(key)] = {'lambda_min_float': lam, 'support': [secs[i] for i in S], 'support_size': len(S),
                         'exact_witness_ratio': float(q), 'certifies_66A_lt_25M': q < tgt, 'certifies_CH_A_lt_M': float(q) * CH < 1}
    return res
out['min_support_witness_by_size'] = rec(best_by_size)
out['best_witness_by_max_section_degree'] = rec(best_by_deg)
(HERE / 'variational_witness.json').write_text(json.dumps(out, indent=1) + '\n')
print(json.dumps({k: out[k] for k in ('inertia', 'frozen_witness', 'eigenvalue_brackets', 'family_inertia_aux')}, indent=1))
for k in ('min_support_witness_by_size', 'best_witness_by_max_section_degree'):
    print(k); [print(' ', kk, round(v['lambda_min_float'], 5), v['support_size'], v['certifies_66A_lt_25M'], v['support']) for kk, v in out[k].items()]
