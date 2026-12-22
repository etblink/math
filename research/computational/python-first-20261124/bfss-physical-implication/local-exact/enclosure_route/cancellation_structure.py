"""Structural vs contingent cancellation in the FIXED52 energy totals (evidence C on the frozen
reconstruction; float only for spectra and random trials, exact rationals for the per-pair data).

Question: are the observed cancellations consequences of identities that hold before the trial's
coefficients are chosen, or contingent on the particular (optimized) coefficients?
Tests on the 16 homogeneous sections (width, degree) of the frozen trial psi = sum_l psi_l:
 (1) per-pair family cancellation rho(l,r) = |sum_f c_f(l,r)| / sum_f |c_f(l,r)|: an identity among
     families that holds for each pair of invariant sections would make rho small for every pair;
 (2) section Gram matrices A_lr, H_lr, M_lr (16x16): positivity (structural), spectra, the generalized
     minimum of A/M over the span (how special the frozen coefficients are);
 (3) random trials psi_lambda = sum lambda_l psi_l and perturbations lambda = 1 + sigma*eps: does the
     small ratio and the cancellation survive a change of coefficients?
Usage: python3 -I cancellation_structure.py DATA_DIR  (as family_breakdown.py)."""
import json, sys, hashlib, random, math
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
g = {'__file__': str(DATA / 'audit_mgf_integral.py'), '__name__': 'cs', 'FP': defaultdict(lambda: defaultdict(F))}
exec(compile(head, str(SRC), 'exec'), g)
FP, blocks = g['FP'], g['blocks']
T = {n: sum(b[n] for b in blocks.values()) for n in ('mass', 'H', 'aux')}
ref = json.loads((SRC.parent / 'audit_mgf_integral.json').read_text())
assert all(T[n] == F(ref['totals'][n]) for n in T)
secs = sorted({l for _, l, _ in FP}); fams = sorted({f for f, _, _ in FP}); idx = {s: i for i, s in enumerate(secs)}
out = {'sections': secs, 'families': fams}
# (1) per-pair family cancellation, exact
for q in ('aux', 'H'):
    rhos, weights = [], []
    for l in secs:
        for r in secs:
            vals = [FP[f, l, r][q] for f in fams if (f, l, r) in FP and q in FP[f, l, r]]
            mag = sum(abs(v) for v in vals)
            if mag == 0: continue
            rhos.append(float(abs(sum(vals)) / mag)); weights.append(float(mag))
    w = np.array(weights); rr = np.array(rhos)
    out[f'per_pair_family_rho_{q}'] = {'pairs': len(rr), 'min': float(rr.min()), 'median': float(np.median(rr)),
        'max': float(rr.max()), 'magnitude_weighted_mean': float((rr * w).sum() / w.sum()),
        'fraction_pairs_rho_below_0.01': float((rr < 0.01).mean()), 'fraction_pairs_rho_below_0.1': float((rr < 0.1).mean())}
# (2) section Gram matrices
def mat(q):
    Mx = np.zeros((16, 16))
    for f in fams:
        for l in secs:
            for r in secs:
                if (f, l, r) in FP and q in FP[f, l, r]: Mx[idx[l], idx[r]] += float(FP[f, l, r][q])
    return Mx
Am, Hm, Mm = mat('aux'), mat('H'), mat('mass')
sym = lambda X: (X + X.T) / 2
for nm, X in (('A', Am), ('H', Hm), ('M', Mm)):
    ev = np.linalg.eigvalsh(sym(X))
    out[f'{nm}_matrix'] = {'asymmetry_rel': float(np.abs(X - X.T).max() / np.abs(X).max()), 'eig_min': float(ev[0]), 'eig_max': float(ev[-1]),
                           'eig_min_over_total': float(ev[0] / float(T['aux' if nm == 'A' else 'H' if nm == 'H' else 'mass']))}
one = np.ones(16)
assert abs(one @ Am @ one / float(T['aux']) - 1) < 1e-9 and abs(one @ Mm @ one / float(T['mass']) - 1) < 1e-9
# generalized minimum of A/M (scale-free); Cholesky of symmetric M
Ms, As = sym(Mm), sym(Am)
Lc = np.linalg.cholesky(Ms); Li = np.linalg.inv(Lc)
gev, gvec = np.linalg.eigh(Li @ As @ Li.T)
out['generalized_A_over_M'] = {'min': float(gev[0]), 'second': float(gev[1]), 'max': float(gev[-1]),
    'frozen': float(one @ As @ one / (one @ Ms @ one)),
    'frozen_component_on_minimizer': float(abs((Lc.T @ one) @ gvec[:, 0]) / np.linalg.norm(Lc.T @ one))}
# (3) random trials and perturbations
rng = np.random.default_rng(20261221)
def stats(lam):
    a = lam @ As @ lam; m = lam @ Ms @ lam
    famabs = sum(abs(sum(lam[idx[l]] * lam[idx[r]] * float(FP[f, l, r].get('aux', 0)) for l in secs for r in secs if (f, l, r) in FP)) for f in fams)
    pairabs = sum(abs(lam[i] * lam[j] * Am[i, j]) for i in range(16) for j in range(16))
    return a / m, famabs / abs(a), pairabs / abs(a)
trials = [stats(rng.standard_normal(16)) for _ in range(200)]
tr = np.array(trials)
out['random_trials'] = {'n': 200, 'A_over_M_median': float(np.median(tr[:, 0])), 'A_over_M_min': float(tr[:, 0].min()),
    'kappa_family_median': float(np.median(tr[:, 1])), 'kappa_pair_median': float(np.median(tr[:, 2])),
    'fraction_below_25_over_66': float((tr[:, 0] < 25 / 66).mean())}
pert = {}
for sigma in (1e-4, 1e-3, 1e-2, 1e-1):
    s = np.array([stats(1 + sigma * rng.standard_normal(16)) for _ in range(100)])
    pert[str(sigma)] = {'A_over_M_median': float(np.median(s[:, 0])), 'A_over_M_max': float(s[:, 0].max()),
                        'fraction_below_25_over_66': float((s[:, 0] < 25 / 66).mean()), 'kappa_family_median': float(np.median(s[:, 1]))}
out['perturbations_of_frozen'] = pert
f0 = stats(one); out['frozen_check'] = {'A_over_M': f0[0], 'kappa_family': f0[1], 'kappa_pair': f0[2]}
# (4) exact linear relations among family bilinear forms (a structural identity valid for all
# coefficients would appear as a rational kernel vector of the family matrices)
def frank(vecs):
    rows = [list(v) for v in vecs]; rk = 0; ncol = len(rows[0]); piv = []
    for c in range(ncol):
        pr = next((i for i in range(rk, len(rows)) if rows[i][c] != 0), None)
        if pr is None: continue
        rows[rk], rows[pr] = rows[pr], rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i][c] != 0:
                fct = rows[i][c] / rows[rk][c]; rows[i] = [a - fct * b for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk
for q in ('aux', 'H'):
    vecs = []
    for f in fams:
        v = [FP[f, l, r].get(q, F(0)) if (f, l, r) in FP else F(0) for l in secs for r in secs]
        if any(v): vecs.append(v)
    sv = [[(a + b) / 2 for a, b in zip(v, [v[16 * (k % 16) + k // 16] for k in range(256)])] for v in vecs]
    out[f'family_matrix_rank_{q}'] = {'families_present': len(vecs), 'rank': frank(vecs), 'rank_symmetrized': frank(sv)}
(HERE / 'cancellation_structure.json').write_text(json.dumps(out, indent=1) + '\n')
print(json.dumps({k: v for k, v in out.items() if k not in ('sections', 'families')}, indent=1))
