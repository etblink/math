"""O5 y in the Spin(6)-singlet model: Re<core_A, Z core_B> from the model cores of model_mass_gram.py, assembled into
the 256 section pairs yPair(l, r) with the 52 Lean rows exactly as o5_y_native_check.py does, and compared with the
exact native pair values stored in ../o5_mass_native_check/out_y_<fixture>.json. Float (evidence C). Each pair's error
is measured against the sum of the absolute values of its terms (the pair sums cancel). Usage:
python3 -I model_y_pairs.py LEAN_ROWS_FILE [fixtures, default 001 135 234]."""
import os, sys, re, json, time, itertools, numpy as np
from fractions import Fraction as F
leanf = sys.argv[1]; fixtures = sys.argv[2:] or ["001", "135", "234"]
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import model_mass_gram as mm                     # sets sys.argv itself; builds sectors and binds the seed
src = open(leanf).read(); body = src[src.index('def rows : List Row :='):]; body = body[:body.index(']')]
rows = [dict(fam=m[1], power=int(m[2]), sP=int(m[3]), uP=int(m[4]), width=int(m[6]), degree=int(m[8]), c=int(m[9]))
        for m in re.findall(r"⟨(\d+), \.(\w+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (\d+), (-?\d+)⟩", body)]
assert len(rows) == 52
def sec(r): return (r['width'], r['degree'])
secs = sorted({sec(r) for r in rows})
report = {}
for fx in fixtures:
    t0 = time.time(); d = tuple(int(t) for t in fx)
    nat = {(tuple(P['l']), tuple(P['r'])): F(P['native']) for P in json.load(open(f"../o5_mass_native_check/out_y_{fx}.json"))['pairs']}
    s = sum(t*t for t in d); u = d[0]**2*d[1]**2 + d[0]**2*d[2]**2 + d[1]**2*d[2]**2
    cores = mm.cores_at(d)
    def Z(w): return mm.lin(*[(d[a], mm.K(w, a, a)) for a in range(3) if d[a]])
    need = sorted({(r['fam'], r['power']) for r in rows}); ZB = {B: Z(cores[B]) for B in need}
    gram = {}; worst_odd = 0.0
    for A in need:
        for B in need:
            re_, _ = mm.inner(cores[A], ZB[B]); e = mm.esc(*A) + mm.esc(*B) + 1
            if e % 2:
                sc = np.sqrt(mm.inner(cores[A], cores[A])[0] * mm.inner(ZB[B], ZB[B])[0]); worst_odd = max(worst_odd, abs(re_) / sc); gram[A, B] = 0.0
            else: gram[A, B] = re_ / 2**(e//2) * mm.g(A[0]) * mm.g(B[0]) / 8072064
    worst = 0.0; worst_zero = 0.0; nz = 0
    for l in secs:
        for r_ in secs:
            terms = [p['c'] * q['c'] * float(s)**(p['sP']+q['sP']) * float(u)**(p['uP']+q['uP']) * gram[(p['fam'], p['power']), (q['fam'], q['power'])]
                     for p in rows if sec(p) == l for q in rows if sec(q) == r_]
            mv = sum(terms); scale = sum(abs(t) for t in terms) or 1.0; nv = float(nat[tuple(l), tuple(r_)])
            if nv: nz += 1; worst = max(worst, abs(mv - nv) / scale)
            else: worst_zero = max(worst_zero, abs(mv) / scale)
    report[fx] = {"pairs": len(nat), "native_nonzero": nz, "max_err_over_term_scale_nonzero": worst,
                  "max_abs_over_term_scale_where_native_zero": worst_zero, "max_odd_e_Re_over_norms": worst_odd, "seconds": round(time.time() - t0)}
    print(fx, report[fx], flush=True)
json.dump(report, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "model_y_pairs_result.json"), "w"), indent=1)
