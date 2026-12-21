"""O5 v and t in the Spin(6)-singlet model at a diagonal fixture.

The native operators of o5_vt_native_check.py are Majorana bilinears in the ops.theta convention (the convention of
howe_model.Kmat):  4 CV = i sum_alpha sum_k d_k Tn_{alpha,(k,k)} 4B_alpha  and  B2_e = sum_{k != e} d_k sum_alpha
Tn_{alpha,(k,k)} Tn_{alpha,e}, e = (a, b) with a, b < 3. Each is converted by howe_model.bilinear_h, which asserts that it
has no pair terms and is flavour-diagonal: a u(6) element plus a constant, i.e. a Spin(6)-invariant operator acting
inside the singlet model. The model cores are those of model_mass_gram.py. The Grams and pair sums copy the native
checker; v and t are compared with the frozen reconstruction records (as natively), and v also with the stored native
pair values (../o5_mass_native_check/out_vt_<fx>.json). Float (evidence C); errors against Cauchy-Schwarz scales.
Usage: python3 -I model_vt.py LEAN_ROWS_FILE ARCHIVE_ROOT FIXTURE"""
import os, sys, re, json, time, numpy as np
from fractions import Fraction as F
leanf, root, fx = sys.argv[1], sys.argv[2], sys.argv[3]
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
import model_mass_gram as mm
from howe_model import bilinear_h
from ops import perm, sign
d = tuple(int(t) for t in fx); t0 = time.time()
src = open(leanf).read(); body = src[src.index('def rows : List Row :='):]; body = body[:body.index(']')]
rows = [dict(fam=m[1], power=int(m[2]), sP=int(m[3]), uP=int(m[4]), width=int(m[6]), degree=int(m[8]), c=int(m[9]))
        for m in re.findall(r"⟨(\d+), \.(\w+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (-?\d+)⟩", body)]
assert len(rows) == 52
s = sum(t*t for t in d); u = d[0]**2*d[1]**2 + d[0]**2*d[2]**2 + d[1]**2*d[2]**2; vv = (d[0]*d[1]*d[2])**2
gam = np.zeros((9, 16, 16))
for i in range(9):
    for b in range(16): gam[i, b, perm[i][b]] = sign[i][b]
g4 = {(i, j): gam[i] @ gam[j] - gam[j] @ gam[i] for i in range(3) for j in range(3)}
def eps(a, b, c): return {(0,1,2):1,(1,2,0):1,(2,0,1):1,(0,2,1):-1,(2,1,0):-1,(1,0,2):-1}.get((a,b,c),0)
def blk(c1, c2, M):
    A = np.zeros((48, 48), complex); A[16*c1:16*c1+16, 16*c2:16*c2+16] = M; return A
# operator sum_{b', b} A[16 c1 + b', 16 c2 + b] theta^{c1}_{b'} theta^{c2}_b (theta^{c2}_b applied first)
CV4 = np.zeros((48, 48), complex)
for k in range(3):
    if not d[k]: continue
    for B_ in range(3):
        for C_ in range(3):
            if B_ == C_ or not (d[B_] and d[C_]): continue
            A_ = 3 - B_ - C_
            CV4 += 1j * d[k] * eps(A_, B_, C_) * d[B_] * d[C_] * blk(k, A_, gam[k].T @ g4[B_, C_])
def B2mat(e):
    A = np.zeros((48, 48), complex)
    for k in range(3):
        if d[k] and (k, k) != e: A += d[k] * blk(k, e[1], gam[k].T @ gam[e[0]])
    return A
ops_h = {'CV4': bilinear_h(CV4, 'CV4')}
for a in range(3):
    for b in range(3):
        if d[a]: ops_h['B2', a, b] = bilinear_h(B2mat((a, b)), f'B2{a}{b}')
consts = {k: complex(c) for k, (h, c) in ops_h.items()}
def apply(key, w):
    h, c = ops_h[key]; return [mm.sectors[k].op(h, (key, k)) @ w[k] + c * w[k] for k in range(7)]
cores = mm.cores_at(d); keys = sorted({(r['fam'], r['power']) for r in rows})
nrm = {A: np.sqrt(mm.inner(cores[A], cores[A])[0]) for A in keys}
vg, tg, vs, ts = {}, {}, {}, {}; odd = 0.0
opn = {}
for B in keys:
    cv = apply('CV4', cores[B]); b2 = {(a, b): apply(('B2', a, b), cores[B]) for a in range(3) if d[a] for b in range(3)}
    for A in keys:
        e = mm.esc(*A) + mm.esc(*B); re_, _ = mm.inner(cores[A], cv); scv = nrm[A] * np.sqrt(mm.inner(cv, cv)[0])
        if (e + 1) % 2: odd = max(odd, abs(re_) / max(scv, 1e-300)); vg[A, B] = 0.0; vs[A, B] = 0.0
        else:
            f = float(F(1, 4 * 2**((e + 1)//2)) * mm.g(A[0]) * mm.g(B[0])) / 8072064; vg[A, B] = re_ * f; vs[A, B] = scv * f
        for a in range(3):
            for b in range(3):
                if not d[a]: tg[A, B, a, b] = ts[A, B, a, b] = 0.0; continue
                re2, _ = mm.inner(cores[A], b2[a, b]); sc = nrm[A] * np.sqrt(mm.inner(b2[a, b], b2[a, b])[0])
                if e % 2: odd = max(odd, abs(re2) / max(sc, 1e-300)); tg[A, B, a, b] = ts[A, B, a, b] = 0.0
                else:
                    f = 0.5 * d[a] * float(F(1, 2**(e//2)) * mm.g(A[0]) * mm.g(B[0])) / 8072064; tg[A, B, a, b] = re2 * f; ts[A, B, a, b] = sc * f
def sec(r): return (r['width'], r['degree'])
secs = sorted({sec(r) for r in rows})
def pairsum(l, r_, val, scl):
    tot = sc = 0.0
    for p in rows:
        if sec(p) != l: continue
        for q in rows:
            if sec(q) != r_: continue
            m = p['c']*q['c'] * float(s)**(p['sP']+q['sP']) * float(u)**(p['uP']+q['uP'])
            A, B = (p['fam'], p['power']), (q['fam'], q['power']); tot += m * val(A, B); sc += abs(m) * scl(A, B)
    return tot, sc
recs = json.load(open(f'{root}/replay/reconstruction_13fit_2hold.json'))['records']
def recmap(fam):
    M = {}
    for R in recs[fam]:
        a, b = (tuple(int(t) for t in z.split(',')) for z in R['pair']); M[a, b] = R.get('coefficients', [])
    return M
vR, tR = recmap('v'), recmap('t')
Gd = [[F(d[a]**2) if a == b else F(0) for b in range(3)] for a in range(3)]
def Gp(p, j, k):
    M = [[F(int(a == b)) for b in range(3)] for a in range(3)]
    for _ in range(p): M = [[sum(M[a][c]*Gd[c][b] for c in range(3)) for b in range(3)] for a in range(3)]
    return M[j][k]
def polyval(cs, j=None, k=None):
    tot = F(0)
    for c in cs:
        i, l, n = c['exponents']; tot += F(c['coefficient']) * F(s)**i * F(u)**l * F(vv)**n * (Gp(c['G_power'], j, k) if j is not None else 1)
    return float(tot)
natv = {(tuple(P['l']), tuple(P['r'])): float(F(P['v_native'])) for P in json.load(open(f"../o5_mass_native_check/out_vt_{fx}.json"))['pairs']}
ev = evz = evn = et = etz = 0.0; nv_nz = nt_nz = 0
for l in secs:
    for r_ in secs:
        vm, vsc = pairsum(l, r_, lambda A, B: vg[A, B], lambda A, B: vs[A, B]); vsc = vsc or 1.0
        key = (l, r_) if (l, r_) in vR else (r_, l); vf = polyval(vR[key])
        if vf: nv_nz += 1; ev = max(ev, abs(vm - vf) / vsc)
        else: evz = max(evz, abs(vm) / vsc)
        evn = max(evn, abs(vm - natv[tuple(l), tuple(r_)]) / vsc)
        for a in range(3):
            for b in range(3):
                tm, tsc = pairsum(l, r_, lambda A, B: tg[A, B, a, b], lambda A, B: ts[A, B, a, b]); tsc = tsc or 1.0
                tf = polyval(tR[l, r_], a, b)
                if tf: nt_nz += 1; et = max(et, abs(tm - tf) / tsc)
                else: etz = max(etz, abs(tm) / tsc)
res = {"fixture": fx, "operator_constants": {str(k): [c.real, c.imag] for k, c in consts.items()},
       "v_frozen_nonzero_pairs": nv_nz, "v_max_err_vs_frozen": ev, "v_max_where_frozen_zero": evz, "v_max_err_vs_native": evn,
       "t_frozen_nonzero_entries": nt_nz, "t_full_max_err_vs_frozen": et, "t_max_where_frozen_zero": etz,
       "odd_parity_max_Re_over_norms": odd, "seconds": round(time.time() - t0)}
print(res, flush=True)
json.dump(res, open(os.path.join(here, f"model_vt_{fx}_result.json"), "w"), indent=1)
