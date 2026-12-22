"""Exact coefficient data for B1 (adapted-mode binding), Gaussian integers / rationals.
Lean side: originalTrialK M a i = I * sum_{al,be} gamma_i[al][be] (sqrt2 th_{al,a+1})(sqrt2 th_{be,a+2}); with
{th_r, th_s} = delta_rs one gets [originalTrialK M a i, mode v] = mode (kact a i v),
  kact a i v (al', A') = 2I ( [A' = c1] sum_be g_i[al'][be] v(be, c2) - [A' = c2] sum_al g_i[al][al'] v(al, c1) ),
c1 = a+1, c2 = a+2 (mod 3). Index r = (alpha, A) <-> x = 16 A + alpha.
C_P = mode g_P (g_P exact Gaussian-integer adapted vectors, Hermitian norm n_P in {8, 16}, bilinear isotropic).
Expand kact a i g_P = sum_Q H[Q][P] g_Q + sum_Q T[Q][P] conj(g_Q) exactly (basis {g_Q, conj g_Q} is orthogonal)."""
import os, sys, json, itertools
from fractions import Fraction as Fr
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
sys.argv = [sys.argv[0], '../o5_mass_native_check']
import importlib.util
spec = importlib.util.spec_from_file_location("euc", os.path.join(here, "exact_uniqueness_certificate.py"))
src = open(os.path.join(here, "exact_uniqueness_certificate.py")).read()
cut = src.index("def to_p(z)")
ns = {"__file__": os.path.join(here, "exact_uniqueness_certificate.py")}
exec(compile(src[:cut], "euc_head", "exec"), ns)          # exact modes only (stops before modular work)
modes, perm, sign = ns["modes"], ns["perm"], ns["sign"]
def gam(i, al, be): return sign[i][al] if perm[i][al] == be else 0
def gmul(a, b): return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])
def kact(a, i, v):        # v: list of 48 Gaussian ints indexed x = 16 A + al
    c1, c2 = (a + 1) % 3, (a + 2) % 3; out = []
    for A in range(3):
        for al in range(16):
            s = (0, 0)
            if A == c1:
                for be in range(16):
                    g = gam(i, al, be)
                    if g: s = (s[0] + g * v[16*c2+be][0], s[1] + g * v[16*c2+be][1])
            if A == c2:
                for a2 in range(16):
                    g = gam(i, a2, al)
                    if g: s = (s[0] - g * v[16*c1+a2][0], s[1] - g * v[16*c1+a2][1])
            out.append(gmul((0, 2), s))
    return out
g = [m["g"] for m in modes]; n = [sum(x*x + y*y for x, y in gp) for gp in g]
def herm(u, w): return (sum(a*c + b*d for (a, b), (c, d) in zip(u, w)), sum(a*d - b*c for (a, b), (c, d) in zip(u, w)))   # sum conj(u) w
def bil(u, w): return (sum(a*c - b*d for (a, b), (c, d) in zip(u, w)), sum(a*d + b*c for (a, b), (c, d) in zip(u, w)))    # sum u w
def expand(a, i):
    H = [[None]*24 for _ in range(24)]; T = [[None]*24 for _ in range(24)]
    for P in range(24):
        w = kact(a, i, g[P])
        for Q in range(24):
            h = herm(g[Q], w); t = bil(g[Q], w)            # <g_Q, w> and <conj g_Q, w> = sum g_Q w
            H[Q][P] = (Fr(h[0], n[Q]), Fr(h[1], n[Q])); T[Q][P] = (Fr(t[0], n[Q]), Fr(t[1], n[Q]))
        # exact reconstruction check
        rec = [(0, 0)] * 48
        for Q in range(24):
            for x in range(48):
                hq = gmul((H[Q][P][0] * n[Q], H[Q][P][1] * n[Q]), g[Q][x]); tq = gmul((T[Q][P][0] * n[Q], T[Q][P][1] * n[Q]), (g[Q][x][0], -g[Q][x][1]))
                rec[x] = (rec[x][0] + Fr(hq[0], n[Q]) + Fr(tq[0], n[Q]), rec[x][1] + Fr(hq[1], n[Q]) + Fr(tq[1], n[Q]))
        assert all(rec[x] == (Fr(w[x][0]), Fr(w[x][1])) for x in range(48)), ("not spanned", a, i, P)
    return H, T
flav = lambda P: P // 6; ell = lambda P: P % 6
res = {}
for (a, i) in [(a, i) for a in range(3) for i in range(9)]:
    H, T = expand(a, i)
    Hnz = [(Q, P) for Q in range(24) for P in range(24) if H[Q][P] != (0, 0)]
    Tnz = [(Q, P) for Q in range(24) for P in range(24) if T[Q][P] != (0, 0)]
    diag_kind = i < 3
    if diag_kind:
        assert not Tnz, ("diagonal generator has pair part", a, i)
        assert all(flav(Q) == flav(P) for Q, P in Hnz)
        assert all(H[Q][P] == H[6*0 + ell(Q)][6*0 + ell(P)] for Q in range(24) for P in range(24) if flav(Q) == flav(P))
    else:
        assert not Hnz, ("transverse generator has u(6) part", a, i)
    dens = sorted({x.denominator for Q in range(24) for P in range(24) for z in (H[Q][P], T[Q][P]) for x in z})
    res[f"{a},{i}"] = {"kind": "diagonal su(6)x1_4" if diag_kind else "transverse pair",
                       "nonzero_H": len(Hnz), "nonzero_T": len(Tnz), "denominators": dens,
                       "H6" if diag_kind else "T_flavour_pairs": ([[f"{H[Q][P][0]}+{H[Q][P][1]}i" for P in range(6)] for Q in range(6)] if diag_kind
                                                                  else sorted({(flav(Q), flav(P)) for Q, P in Tnz}))}
    print(a, i, res[f"{a},{i}"]["kind"], len(Hnz), len(Tnz), dens, flush=True)
json.dump({"norms": n, "generators": res}, open(os.path.join(here, "b1_coefficients_result.json"), "w"), indent=1, default=str)
