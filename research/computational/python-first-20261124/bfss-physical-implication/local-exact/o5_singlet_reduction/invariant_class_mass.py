"""Exact test (Fractions): every native mass core Gram entry Re<core_A, core_B> (normalized, as in the exact
certificates) is a homogeneous polynomial of degree D = deg A + deg B in the invariants s = tr G, u = e2(G),
v = det G of G = x^T x (degrees 2, 4, 6), deg S_p = p, deg Phi_p = deg H3_p = p + 3.
Coefficients are solved exactly from the first N(D) fixtures (full-rank subset) and checked at every other
fixture with exact data (13 fit fixtures + 135, 234). Reports N(D) per entry and totals (evidence C, exact)."""
import os, sys, json, glob, itertools
from fractions import Fraction as F
here = os.path.dirname(os.path.abspath(__file__))
data = {}
for f in sorted(glob.glob(os.path.join(here, '..', 'o5_exact_modular', 'mass_exact_certificates', 'mass_exact_???.json'))):
    fx = os.path.basename(f)[11:14]; data[fx] = {k: F(v) for k, v in json.load(open(f))['core_gram'].items()}
for fx in ('135', '234'):
    data[fx] = {k: F(v) for k, v in json.load(open(os.path.join(here, '..', 'o5_mass_native_check', f'out_{fx}.json')))['core_gram'].items()}
def deg(key):
    f = 'H3' if key.startswith('H3') else ('Phi' if key.startswith('Phi') else 'S'); p = int(key[len(f):])
    return p if f == 'S' else p + 3
def inv(fx):
    d = [int(c) for c in fx]; s = sum(t*t for t in d); u = d[0]**2*d[1]**2 + d[0]**2*d[2]**2 + d[1]**2*d[2]**2; v = (d[0]*d[1]*d[2])**2
    return s, u, v
def monos(D):
    return [(a, b, c) for c in range(D // 6 + 1) for b in range(D // 4 + 1) for a in range(D // 2 + 1) if 2*a + 4*b + 6*c == D]
def solve(A, y):          # exact Gaussian elimination, square
    n = len(A); M = [row[:] + [y[i]] for i, row in enumerate(A)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0); M[c], M[p] = M[p], M[c]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c] / M[c][c]; M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return [M[i][n] / M[i][i] for i in range(n)]
fixtures = sorted(data); keys = sorted(data[fixtures[0]])
res = {"fixtures": fixtures, "entries": len(keys)}; per = {}; total_coeffs = 0; checks = 0; zero_odd = 0
for key in keys:
    A_, B_ = key.split('|'); D = deg(A_) + deg(B_)
    if D % 2:
        assert all(data[fx][key] == 0 for fx in fixtures); zero_odd += 1; continue
    ms = monos(D); N = len(ms)
    # choose a full-rank subset of fixtures greedily
    rows, use = [], []
    for fx in fixtures:
        s, u, v = inv(fx); r = [F(s)**a * F(u)**b * F(v)**c for a, b, c in ms]
        test = rows + [r]
        # rank check by elimination
        import copy
        M = [x[:] for x in test]; rk = 0
        for c in range(N):
            piv = next((i for i in range(rk, len(M)) if M[i][c] != 0), None)
            if piv is None: continue
            M[rk], M[piv] = M[piv], M[rk]
            for i in range(len(M)):
                if i != rk and M[i][c] != 0:
                    f = M[i][c] / M[rk][c]; M[i] = [a - f * b for a, b in zip(M[i], M[rk])]
            rk += 1
        if rk == len(test): rows.append(r); use.append(fx)
        if len(rows) == N: break
    assert len(rows) == N, ("design not full rank", key, D)
    coef = solve(rows, [data[fx][key] for fx in use])
    for fx in fixtures:
        if fx in use: continue
        s, u, v = inv(fx); val = sum(cf * F(s)**a * F(u)**b * F(v)**c for cf, (a, b, c) in zip(coef, ms))
        assert val == data[fx][key], ("invariant class fails", key, fx); checks += 1
    per[key] = {"D": D, "N": N}; total_coeffs += N
res.update({"even_entries": len(per), "odd_entries_identically_zero": zero_odd, "total_coefficients": total_coeffs,
            "max_N": max(v["N"] for v in per.values()), "exact_out_of_sample_checks": checks,
            "symmetric_distinct_coefficients": sum(v["N"] for k, v in per.items() if k.split('|')[0] <= k.split('|')[1]),
            "fixture_values_explicit_route": len(fixtures) * len(keys), "per_entry": per})
print({k: v for k, v in res.items() if k != "per_entry"})
json.dump(res, open(os.path.join(here, "invariant_class_mass_result.json"), "w"), indent=1)
